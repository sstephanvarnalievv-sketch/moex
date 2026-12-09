import os
import json
import csv
import io
import math
import asyncio
import logging
import re
import html as _html
import ssl
import time
import uuid
import xml.etree.ElementTree as ET

try:
    import certifi
except ImportError:
    certifi = None
from datetime import datetime, timedelta, timezone
from email.utils import parsedate_to_datetime
from pathlib import Path
from statistics import mean

import aiohttp
from aiohttp import web
from dotenv import load_dotenv

import pandas as pd
import numpy as np
import pandas_ta as ta

from telegram import (
    Update, InlineKeyboardButton, InlineKeyboardMarkup,
    ReplyKeyboardMarkup, KeyboardButton, BotCommand, ReplyKeyboardRemove,
)
from telegram.ext import (
    Application,
    BasePersistence,
    CommandHandler,
    MessageHandler,
    CallbackQueryHandler,
    filters,
    ContextTypes,
)

try:
    from google import genai as google_genai
    from google.genai import types as genai_types
except ImportError:
    google_genai = None
    genai_types  = None

try:
    from groq import Groq
except ImportError:
    Groq = None

load_dotenv()

TELEGRAM_TOKEN = os.getenv("TELEGRAM_TOKEN", "")
TINKOFF_TOKEN  = os.getenv("TINKOFF_TOKEN", "")
GEMINI_API_KEY = os.getenv("GEMINI_API_KEY", "")
GROQ_API_KEY   = os.getenv("GROQ_API_KEY", "")
OPENROUTER_API_KEY = os.getenv("OPENROUTER_API_KEY", "")
PORT = int(os.getenv("PORT", 8080))
ADMIN_CHAT_ID = os.getenv("ADMIN_CHAT_ID", "").strip()

logging.basicConfig(
    level=logging.INFO,
    format="%(asctime)s | %(levelname)s | %(name)s | %(message)s",
)
logger = logging.getLogger("moex_railway_bot")
# httpx на уровне INFO пишет в лог полный URL запроса к Telegram, а в нём ТОКЕН БОТА
# (…/bot<ТОКЕН>/getUpdates): любой, кто увидит логи Railway, получает управление ботом.
for _noisy in ("httpx", "httpcore", "hpack"):
    logging.getLogger(_noisy).setLevel(logging.WARNING)

# === 🔐 TLS: доверенный контекст = certifi + сертификаты Минцифры ===
# Т-Банк переводит T-API с сертификатов GlobalSign на сертификаты НУЦ Минцифры
# России (Russian Trusted CA). Эти сертификаты не входят в стандартный bundle
# certifi/системный trust-store за пределами РФ (в частности - на Railway),
# из-за чего запросы к invest-public-api.tinkoff.ru падали с
# SSLCertVerificationError "self-signed certificate in certificate chain".
# ssl=False (полное отключение проверки) НЕ используется намеренно: в
# заголовках запросов передаётся боевой TINKOFF_TOKEN, и отключение
# верификации сервера сделало бы бота уязвимым к MITM с перехватом токена.
# Вместо этого доверенный контекст включает И стандартный certifi (пока
# используется GlobalSign), И оба сертификата Минцифры (после переключения) -
# так что запросы проходят независимо от того, какой сертификат в данный
# момент отдаёт сервер Т-Банка.
# >>> tls_fix (сертификаты НУЦ Минцифры: корень встроен, промежуточные докачиваются по отпечаткам) >>>
def _build_tls_fix():
    """
    tls_fix - доверенный TLS-контекст для российских источников (НУЦ Минцифры): iss.moex.com, cbr.ru, T-Invest API и др.

    Почему падает: серверы на цепочке Минцифры (Russian Trusted Root CA) не входят в стандартный certifi, а часть из них
    НЕ ОТДАЁТ промежуточный сертификат - его нужно иметь у клиента. Оба промежуточных называются одинаково
    ("Russian Trusted Sub CA"), но это разные сертификаты: 2022-2027 (лежит на Госуслугах) и 2024-2029
    (нужен для новых сертификатов). С одним только старым проверка падает: "unable to get local issuer certificate".

    Что делает модуль (всё БЕЗ отключения проверки - ssl=False не используется):
      1. Контекст = certifi + встроенный корень + всё из certs/ (*.pem|*.crt|*.cer|*.der, PEM или DER) + EXTRA_CA_FILE/EXTRA_CA_PEM.
      2. Докачивает известные промежуточные с официальных адресов. Принимается ТОЛЬКО сертификат с совпавшим SHA-256
         (отпечатки опубликованы НУЦ/Мосбиржей/интеграторами) - поэтому подмена по дороге невозможна, даже по http.
      3. Самолечение для будущих выпусков: при ошибке "нет промежуточного" берёт URL из AIA листа сертификата (только домены
         НУЦ), качает и принимает, если он подписан уже доверенным центром (нужен пакет cryptography; без него - только п.2).
      4. VERIFY_X509_STRICT снимается: строгий профиль Python 3.13 отвергает корень Минцифры (нет некоторых расширений);
         проверка цепочки и имени хоста остаётся полной.
      5. Собранный набор доверия пишется в bundle-файл и прокидывается в SSL_CERT_FILE / REQUESTS_CA_BUNDLE /
         CURL_CA_BUNDLE / GRPC_DEFAULT_SSL_ROOTS_FILE_PATH - чтобы httpx, requests, gRPC и SDK тоже доверяли (если эти
         переменные не заданы вручную).
      6. check_hosts() - диагностика по списку хостов с понятной причиной и подсказкой.
    """
    import hashlib
    import logging
    import os
    import re
    import socket
    import ssl
    import tempfile
    import threading
    import time
    import urllib.parse
    import urllib.request
    from concurrent.futures import ThreadPoolExecutor
    from pathlib import Path

    try:
        import certifi
    except Exception:                       # certifi нет - используем системное хранилище
        certifi = None
    try:
        from cryptography import x509 as _x509
        from cryptography.x509.oid import AuthorityInformationAccessOID as _AIA_OID
    except Exception:
        _x509 = None
        _AIA_OID = None

    logger = logging.getLogger("tls_fix")

    # Корневой сертификат НУЦ Минцифры. SHA-256 сверен с опубликованным отпечатком (см. ROOT_FP), действует до 27.02.2032.
    ROOT_PEM = """-----BEGIN CERTIFICATE-----
    MIIFwjCCA6qgAwIBAgICEAAwDQYJKoZIhvcNAQELBQAwcDELMAkGA1UEBhMCUlUx
    PzA9BgNVBAoMNlRoZSBNaW5pc3RyeSBvZiBEaWdpdGFsIERldmVsb3BtZW50IGFu
    ZCBDb21tdW5pY2F0aW9uczEgMB4GA1UEAwwXUnVzc2lhbiBUcnVzdGVkIFJvb3Qg
    Q0EwHhcNMjIwMzAxMjEwNDE1WhcNMzIwMjI3MjEwNDE1WjBwMQswCQYDVQQGEwJS
    VTE/MD0GA1UECgw2VGhlIE1pbmlzdHJ5IG9mIERpZ2l0YWwgRGV2ZWxvcG1lbnQg
    YW5kIENvbW11bmljYXRpb25zMSAwHgYDVQQDDBdSdXNzaWFuIFRydXN0ZWQgUm9v
    dCBDQTCCAiIwDQYJKoZIhvcNAQEBBQADggIPADCCAgoCggIBAMfFOZ8pUAL3+r2n
    qqE0Zp52selXsKGFYoG0GM5bwz1bSFtCt+AZQMhkWQheI3poZAToYJu69pHLKS6Q
    XBiwBC1cvzYmUYKMYZC7jE5YhEU2bSL0mX7NaMxMDmH2/NwuOVRj8OImVa5s1F4U
    zn4Kv3PFlDBjjSjXKVY9kmjUBsXQrIHeaqmUIsPIlNWUnimXS0I0abExqkbdrXbX
    YwCOXhOO2pDUx3ckmJlCMUGacUTnylyQW2VsJIyIGA8V0xzdaeUXg0VZ6ZmNUr5Y
    Ber/EAOLPb8NYpsAhJe2mXjMB/J9HNsoFMBFJ0lLOT/+dQvjbdRZoOT8eqJpWnVD
    U+QL/qEZnz57N88OWM3rabJkRNdU/Z7x5SFIM9FrqtN8xewsiBWBI0K6XFuOBOTD
    4V08o4TzJ8+Ccq5XlCUW2L48pZNCYuBDfBh7FxkB7qDgGDiaftEkZZfApRg2E+M9
    G8wkNKTPLDc4wH0FDTijhgxR3Y4PiS1HL2Zhw7bD3CbslmEGgfnnZojNkJtcLeBH
    BLa52/dSwNU4WWLubaYSiAmA9IUMX1/RpfpxOxd4Ykmhz97oFbUaDJFipIggx5sX
    ePAlkTdWnv+RWBxlJwMQ25oEHmRguNYf4Zr/Rxr9cS93Y+mdXIZaBEE0KS2iLRqa
    OiWBki9IMQU4phqPOBAaG7A+eP8PAgMBAAGjZjBkMB0GA1UdDgQWBBTh0YHlzlpf
    BKrS6badZrHF+qwshzAfBgNVHSMEGDAWgBTh0YHlzlpfBKrS6badZrHF+qwshzAS
    BgNVHRMBAf8ECDAGAQH/AgEEMA4GA1UdDwEB/wQEAwIBhjANBgkqhkiG9w0BAQsF
    AAOCAgEAALIY1wkilt/urfEVM5vKzr6utOeDWCUczmWX/RX4ljpRdgF+5fAIS4vH
    tmXkqpSCOVeWUrJV9QvZn6L227ZwuE15cWi8DCDal3Ue90WgAJJZMfTshN4OI8cq
    W9E4EG9wglbEtMnObHlms8F3CHmrw3k6KmUkWGoa+/ENmcVl68u/cMRl1JbW2bM+
    /3A+SAg2c6iPDlehczKx2oa95QW0SkPPWGuNA/CE8CpyANIhu9XFrj3RQ3EqeRcS
    AQQod1RNuHpfETLU/A2gMmvn/w/sx7TB3W5BPs6rprOA37tutPq9u6FTZOcG1Oqj
    C/B7yTqgI7rbyvox7DEXoX7rIiEqyNNUguTk/u3SZ4VXE2kmxdmSh3TQvybfbnXV
    4JbCZVaqiZraqc7oZMnRoWrXRG3ztbnbes/9qhRGI7PqXqeKJBztxRTEVj8ONs1d
    WN5szTwaPIvhkhO3CO5ErU2rVdUr89wKpNXbBODFKRtgxUT70YpmJ46VVaqdAhOZ
    D9EUUn4YaeLaS8AjSF/h7UkjOibNc4qVDiPP+rkehFWM66PVnP1Msh93tc+taIfC
    EYVMxjh8zNbFuoc7fzvvrFILLe7ifvEIUqSVIC/AzplM/Jxw7buXFeGP1qVCBEHq
    391d/9RAfaZ12zkwFsl+IKwE/OZxW8AHa9i1p4GO0YSNuczzEm4=
    -----END CERTIFICATE-----"""

    ROOT_FP = "d26d2d0231b7c39f92cc738512ba54103519e4405d68b5bd703e9788ca8ecf31"
    SUB2022_FP = "bbbde2103e790b999ec62bd03cf625a5a2e7c316e10afe6a490eedead8b3fd9b"
    SUB2024_FP = "21557850" "36c900dbb5f1bb2a1569c80c55595bd6bf94867a29bbddbc7d88a3f2"

    # fp -> (имя, [адреса загрузки]). Содержимое проверяется по fp, поэтому источники могут быть любыми.
    PINNED = {
        ROOT_FP: ("Russian Trusted Root CA (2022-2032)", ["https://gu-st.ru/content/lending/russian_trusted_root_ca_pem.crt"]),
        SUB2022_FP: ("Russian Trusted Sub CA (2022-2027)", ["https://gu-st.ru/content/lending/russian_trusted_sub_ca_pem.crt"]),
        SUB2024_FP: ("Russian Trusted Sub CA (2024-2029)", [
            "http://nuc-cdp.digital.gov.ru/cdp/subca_ssl_rsa2024.crt",
            "https://raw.githubusercontent.com/iiigreen/restricted-russian-ca/main/Russian_Trusted_Sub_CA_2024.cer",
        ]),
    }
    # AIA-адреса принимаем только с доменов НУЦ (защита от SSRF: адрес берётся из сертификата чужого сервера)
    ALLOWED_AIA_SUFFIXES = ("digital.gov.ru", "gosuslugi.ru", "gu-st.ru")
    BUNDLE_ENV_VARS = ("SSL_CERT_FILE", "REQUESTS_CA_BUNDLE", "CURL_CA_BUNDLE", "GRPC_DEFAULT_SSL_ROOTS_FILE_PATH")

    _PEM_RE = re.compile(r"-----BEGIN CERTIFICATE-----.+?-----END CERTIFICATE-----", re.S)


    class _State:
        ctx = None
        pool = {}                     # fp -> {"der", "name", "src"}
        lock = threading.RLock()
        bundle_path = None
        user_env = {}                 # переменные окружения, заданные пользователем до нас
        last = {"ts": 0.0, "failed": 0, "results": []}


    S = _State()


    def fp_of(der: bytes) -> str:
        return hashlib.sha256(der).hexdigest()


    def parse_certs(blob: bytes) -> list:
        """PEM (в т.ч. несколько блоков в файле) или одиночный DER -> список DER. Мусор игнорируется."""
        out = []
        try:
            txt = blob.decode("ascii")
        except Exception:
            txt = None
        if txt and "BEGIN CERTIFICATE" in txt:
            for m in _PEM_RE.findall(txt):
                try:
                    out.append(ssl.PEM_cert_to_DER_cert(m))
                except Exception:
                    continue
        elif blob[:1] == b"\x30" and len(blob) > 100:
            out.append(bytes(blob))
        return out


    def _new_context() -> ssl.SSLContext:
        ctx = ssl.create_default_context(cafile=certifi.where()) if certifi is not None else ssl.create_default_context()
        if hasattr(ssl, "VERIFY_X509_STRICT"):
            ctx.verify_flags &= ~ssl.VERIFY_X509_STRICT        # см. п.4 в докстринге; цепочка и hostname проверяются полностью
        return ctx


    def add_cert(der: bytes, name: str, src: str) -> bool:
        """Добавляет сертификат в доверенные (если ещё нет). True - добавлен."""
        fp = fp_of(der)
        with S.lock:
            if fp in S.pool:
                return False
            try:
                S.ctx.load_verify_locations(cadata=ssl.DER_cert_to_PEM_cert(der))
            except Exception as e:
                logger.warning(f"TLS: не удалось загрузить {name} ({src}): {e}")
                return False
            S.pool[fp] = {"der": der, "name": name, "src": src}
        logger.info(f"TLS: добавлен доверенный сертификат: {name} [{src}] sha256={fp[:16]}...")
        return True


    def build_context(certs_dir=None) -> ssl.SSLContext:
        """Создаёт (и запоминает) доверенный контекст. Вызывать один раз при старте."""
        with S.lock:
            S.ctx = _new_context()
            S.pool = {}
            S.user_env = {k: os.environ.get(k) for k in BUNDLE_ENV_VARS if os.environ.get(k)}
        add_cert(ssl.PEM_cert_to_DER_cert(ROOT_PEM), PINNED[ROOT_FP][0], "встроен в код")
        if certs_dir:
            d = Path(certs_dir)
            if d.is_dir():
                for p in sorted(d.iterdir()):
                    if p.suffix.lower() in (".pem", ".crt", ".cer", ".der") and p.is_file():
                        try:
                            found = parse_certs(p.read_bytes())
                        except Exception as e:
                            logger.warning(f"TLS: не прочитан {p.name}: {e}")
                            continue
                        if not found:
                            logger.warning(f"TLS: в {p.name} нет сертификатов (ожидается PEM или DER)")
                        for der in found:
                            known = PINNED.get(fp_of(der))
                            add_cert(der, known[0] if known else p.stem, f"certs/{p.name}")
        extra_file = os.environ.get("EXTRA_CA_FILE", "").strip()
        if extra_file and Path(extra_file).is_file():
            for der in parse_certs(Path(extra_file).read_bytes()):
                add_cert(der, "EXTRA_CA_FILE", extra_file)
        extra_pem = os.environ.get("EXTRA_CA_PEM", "").strip()
        if extra_pem:
            for der in parse_certs(extra_pem.replace("\\n", "\n").encode()):
                add_cert(der, "EXTRA_CA_PEM", "env")
        return S.ctx


    # ───────────── загрузка и проверка ─────────────
    def _download(url: str, timeout: float = 8.0, limit: int = 65536) -> bytes:
        """Скачивание публичного сертификата ЦС. TLS здесь не проверяется намеренно: содержимое принимается
        только по отпечатку (pinned) или по подписи доверенного центра - канал доверия не нужен."""
        ctx = ssl.create_default_context()
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        req = urllib.request.Request(url, headers={"User-Agent": "moex-bot-tls/1.0"})
        with urllib.request.urlopen(req, timeout=timeout, context=ctx) as r:
            return r.read(limit)


    def ensure_known_intermediates() -> dict:
        """Докачивает известные промежуточные, которых нет в пуле. Принимает ТОЛЬКО совпавший по SHA-256."""
        res = {}
        for fp, (name, urls) in PINNED.items():
            if fp in S.pool:
                res[name] = "уже есть"
                continue
            status = "не скачан"
            for url in urls:
                try:
                    for der in parse_certs(_download(url)):
                        if fp_of(der) == fp:
                            add_cert(der, name, url)
                            status = f"загружен ({url})"
                            break
                        status = f"отпечаток не совпал ({url}) - отклонён"
                    if fp in S.pool:
                        break
                except Exception as e:
                    status = f"ошибка {url}: {str(e)[:60]}"
            res[name] = status
        if any(v.startswith("загружен") for v in res.values()):
            export_env()
        return res


    def _issued_by_trusted(der: bytes) -> bool:
        """Подписан ли сертификат одним из уже доверенных (нужен cryptography)."""
        if _x509 is None:
            return False
        try:
            cand = _x509.load_der_x509_certificate(der)
        except Exception:
            return False
        with S.lock:
            issuers = [v["der"] for v in S.pool.values()]
        for idr in issuers:
            try:
                cand.verify_directly_issued_by(_x509.load_der_x509_certificate(idr))
                return True
            except Exception:
                continue
        return False


    def _aia_urls(leaf_der: bytes) -> list:
        urls = []
        if _x509 is not None:
            try:
                c = _x509.load_der_x509_certificate(leaf_der)
                ext = c.extensions.get_extension_for_class(_x509.AuthorityInformationAccess)
                for d in ext.value:
                    if d.access_method == _AIA_OID.CA_ISSUERS:
                        urls.append(d.access_location.value)
            except Exception:
                pass
        if not urls:
            urls = [m.decode("ascii", "ignore") for m in
                    re.findall(rb"https?://[\x21-\x7e]{4,200}?\.(?:crt|cer|der|pem)", leaf_der)]
        return urls


    def _host_allowed(url: str, suffixes) -> bool:
        try:
            u = urllib.parse.urlparse(url)
            h = (u.hostname or "").lower()
            return u.scheme in ("http", "https") and any(h == s or h.endswith("." + s) for s in suffixes)
        except Exception:
            return False


    def handshake(host: str, port: int = 443, timeout: float = 8.0, ctx=None) -> tuple:
        """(ok, текст ошибки, verify_code). Проверка цепочки и имени хоста - полная."""
        ctx = ctx or S.ctx
        try:
            with socket.create_connection((host, port), timeout=timeout) as sock:
                with ctx.wrap_socket(sock, server_hostname=host) as s:
                    s.version()
            return True, "", None
        except ssl.SSLCertVerificationError as e:
            return False, e.verify_message or str(e), e.verify_code
        except ssl.SSLError as e:
            return False, str(e), None
        except OSError as e:
            return False, f"сеть: {e}", None


    def _fetch_leaf(host: str, port: int, timeout: float) -> bytes:
        ctx = ssl.create_default_context()
        ctx.check_hostname = False
        ctx.verify_mode = ssl.CERT_NONE
        with socket.create_connection((host, port), timeout=timeout) as sock:
            with ctx.wrap_socket(sock, server_hostname=host) as s:
                return s.getpeercert(binary_form=True)


    def heal_host(host: str, port: int = 443, timeout: float = 8.0, allowed_suffixes=ALLOWED_AIA_SUFFIXES) -> tuple:
        """Если не хватает промежуточного - находит его по AIA и добавляет (только при подписи доверенным центром
        или совпавшем отпечатке). Возвращает (ok, ошибка, [добавленные])."""
        ok, err, code = handshake(host, port, timeout)
        if ok:
            return True, "", []
        added = []
        if code in (20, 21) or "issuer" in err.lower() or "first certificate" in err.lower():
            try:
                for url in _aia_urls(_fetch_leaf(host, port, timeout)):
                    if not _host_allowed(url, allowed_suffixes):
                        logger.warning(f"TLS: AIA-адрес {url} вне разрешённых доменов - пропущен")
                        continue
                    try:
                        for der in parse_certs(_download(url, timeout)):
                            if fp_of(der) in PINNED or _issued_by_trusted(der):
                                if add_cert(der, "промежуточный (AIA)", url):
                                    added.append(url)
                            else:
                                logger.warning(f"TLS: сертификат с {url} НЕ принят: нет совпадения отпечатка и подписи доверенного центра")
                    except Exception as e:
                        logger.debug(f"TLS: загрузка {url}: {e}")
            except Exception as e:
                logger.debug(f"TLS: heal {host}: {e}")
            if added:
                export_env()
                ok, err, code = handshake(host, port, timeout)
        return ok, err, added


    def hint(err: str) -> str:
        e = (err or "").lower()
        if not e:
            return ""
        if "issuer" in e or "first certificate" in e:
            return "сервер не отдаёт промежуточный сертификат, а у бота его нет (проверьте Sub CA 2024 в certs/)"
        if "self-signed" in e or "self signed" in e:
            return "корень не доверен: нет Russian Trusted Root CA"
        if "authority key identifier" in e or "key usage" in e or "basic constraints" in e or "strict" in e:
            return "строгий профиль проверки отвергает сертификат (Python 3.13+)"
        if "expired" in e:
            return "срок действия сертификата истёк"
        if "hostname" in e or "mismatch" in e or "not valid for" in e or "doesn't match" in e or "does not match" in e:
            return "сертификат выдан на другое имя хоста"
        if e.startswith("сеть:") or "timed out" in e or "refused" in e:
            return "сетевая проблема (не TLS)"
        return "см. текст ошибки"


    def check_hosts(hosts, heal: bool = True, timeout: float = 8.0, workers: int = 8) -> list:
        def one(h):
            host, _, port = h.partition(":")
            port = int(port or 443)
            if heal:
                ok, err, added = heal_host(host, port, timeout)
            else:
                ok, err, _c = handshake(host, port, timeout)
                added = []
            return {"host": h, "ok": ok, "err": err, "hint": "" if ok else hint(err), "healed": added}
        with ThreadPoolExecutor(max_workers=workers) as ex:
            return list(ex.map(one, hosts))


    def maintain(hosts, interval_ok: float = 6 * 3600, interval_fail: float = 900, force: bool = False):
        """Периодическое обслуживание: докачка промежуточных + проверка хостов с самолечением.
        Возвращает результаты или None, если ещё не время."""
        now = time.time()
        wait = interval_fail if S.last["failed"] else interval_ok
        if not force and S.last["ts"] and now - S.last["ts"] < wait:
            return None
        ensure_known_intermediates()
        res = check_hosts(hosts, heal=True)
        S.last = {"ts": now, "failed": sum(1 for r in res if not r["ok"] and not r["err"].startswith("сеть:")), "results": res}
        return res


    def describe() -> list:
        """Список доверенных российских сертификатов в пуле (для диагностики)."""
        out = []
        for fp, v in S.pool.items():
            rec = {"name": v["name"], "src": v["src"], "sha256": ":".join(fp[i:i + 2] for i in range(0, 8, 2)).upper() + "…"}
            if _x509 is not None:
                try:
                    c = _x509.load_der_x509_certificate(v["der"])
                    rec["until"] = c.not_valid_after_utc.strftime("%Y-%m-%d") if hasattr(c, "not_valid_after_utc") else str(c.not_valid_after)[:10]
                except Exception:
                    pass
            out.append(rec)
        return out


    def export_env() -> str:
        """Пишет bundle (certifi + пул) и прокидывает его в переменные окружения для httpx/requests/gRPC/SDK.
        Переменные, заданные пользователем вручную, не перезаписываются."""
        try:
            parts = []
            if certifi is not None:
                parts.append(Path(certifi.where()).read_text(encoding="utf-8", errors="ignore"))
            with S.lock:
                for v in S.pool.values():
                    parts.append(ssl.DER_cert_to_PEM_cert(v["der"]))
            path = Path(tempfile.gettempdir()) / "moex_bot_ca_bundle.pem"
            tmp = path.with_suffix(".tmp")
            tmp.write_text("\n".join(parts), encoding="utf-8")
            ssl.create_default_context(cafile=str(tmp))          # проверка, что файл читается; иначе исключение
            os.replace(tmp, path)
            S.bundle_path = str(path)
            for k in BUNDLE_ENV_VARS:
                if k not in S.user_env:
                    os.environ[k] = str(path)
            return str(path)
        except Exception as e:
            logger.warning(f"TLS: bundle для остальных библиотек не создан: {e}")
            return ""

    import types as _types
    return _types.SimpleNamespace(**{k: v for k, v in locals().items() if not k.startswith('__')})


_TLS = _build_tls_fix()


def _build_trusted_ssl_context() -> ssl.SSLContext:
    """certifi + корень Минцифры (встроен) + certs/*.pem|crt|cer|der + докачка Sub CA по SHA-256 + самолечение по AIA.
    Проверка сертификата НЕ отключается (в запросах уходит боевой токен). Подробности - докстринг tls_fix."""
    ctx = _TLS.build_context(Path(__file__).resolve().parent / "certs")
    _TLS.export_env()          # то же доверие - для httpx / requests / gRPC / SDK
    logger.info("TLS: доверенные сертификаты РФ: " + ", ".join(v["name"] for v in _TLS.S.pool.values()))
    return ctx


_TRUSTED_SSL_CTX = _build_trusted_ssl_context()
import threading as _tls_threading
_tls_threading.Thread(target=_TLS.ensure_known_intermediates, daemon=True).start()     # докачка Sub CA 2024 в фоне
# <<< tls_fix <<<

from functools import wraps

# === 🔒 ЗАЩИТА АДМИНИСТРИРОВАНИЯ (AUTH DECORATOR) ===
def admin_only(func):
    """Декоратор: ограничивает выполнение команды только для ADMIN_CHAT_ID."""
    @wraps(func)
    async def wrapper(update: Update, context: ContextTypes.DEFAULT_TYPE, *args, **kwargs):
        user_id = str(update.effective_chat.id) if update.effective_chat else ""
        if ADMIN_CHAT_ID and user_id != ADMIN_CHAT_ID:
            await update.message.reply_text("⛔️ <b>Эта команда доступна только администратору бота.</b>", parse_mode="HTML")
            return
        return await func(update, context, *args, **kwargs)
    return wrapper

# === 🔐 АТОМАРНЫЙ ЗАМОК ДЛЯ ХРАНИЛИЩА СДЕЛОК ===
_TRADE_STORE_LOCK = asyncio.Lock()

# === HEARTBEAT ПУЛЬС ДЛЯ ФОНОВЫХ ЗАДАЧ ===
_LOOP_HEARTBEATS: dict[str, float] = {}

def _update_heartbeat(loop_name: str) -> None:
    _LOOP_HEARTBEATS[loop_name] = time.time()

if google_genai and GEMINI_API_KEY:
    try:
        _gemini_client = google_genai.Client(api_key=GEMINI_API_KEY)
        
        GEMINI_MODEL = os.getenv("GEMINI_MODEL", "gemini-2.5-flash").strip() or "gemini-2.5-flash"
    except Exception as _ge:
        logger.warning(f"Gemini init error: {_ge}")
        _gemini_client = None
        GEMINI_MODEL   = ""
else:
    _gemini_client = None
    GEMINI_MODEL   = ""

gemini_model = _gemini_client

groq_client = Groq(api_key=GROQ_API_KEY) if Groq and GROQ_API_KEY else None
openrouter_client = None
if OPENROUTER_API_KEY:
    try:
        import httpx
        openrouter_client = httpx.Client(headers={"Authorization": f"Bearer {OPENROUTER_API_KEY}"})
    except Exception as e:
        logger.warning(f"OpenRouter init error: {e}")

def _log_sdk_versions() -> None:
    """Версии библиотек - в лог при старте: ведут себя по-разному (ThinkingConfig, reasoning_effort,
    link_preview_options), и по логу Railway видно, что реально установлено."""
    try:
        from importlib.metadata import version, PackageNotFoundError
    except Exception:
        return
    found = []
    for pkg in ("google-genai", "groq", "python-telegram-bot", "httpx", "pandas", "aiohttp", "redis"):
        try:
            found.append(f"{pkg} {version(pkg)}")
        except PackageNotFoundError:
            found.append(f"{pkg} -")
        except Exception:
            pass
    logger.info("Библиотеки: " + ", ".join(found))

_log_sdk_versions()

def _ai_provider_available() -> bool:
    """Есть хотя бы один провайдер каскада _gemini_call: Gemini -> Groq -> OpenRouter."""
    return bool(gemini_model or groq_client or openrouter_client)

# llama-3.3-70b-versatile и llama-3.1-8b-instant сняты Groq с бесплатного тарифа 16.08.2026 (404).
# Актуальные: gpt-oss-120b/20b; если и они уйдут - _groq_call сам найдёт доступные через models.list().
GROQ_MODELS = [m.strip() for m in os.getenv(
    "GROQ_MODELS", "openai/gpt-oss-120b,openai/gpt-oss-20b,qwen/qwen3.6-27b").split(",") if m.strip()]

TINKOFF_API = "https://invest-public-api.tinkoff.ru/rest"

MOEX_STOCKS = {
    
    "GAZP":  ("BBG004730RP0", "Газпром",               "нефтегаз",
              {"газпром", "gazprom", "газовый холдинг", "миллер"}),
    "LKOH":  ("BBG004731032", "Лукойл",                "нефтегаз",
              {"лукойл", "lukoil", "алекперов"}),
    "ROSN":  ("BBG004731354", "Роснефть",              "нефтегаз",
              {"роснефть", "rosneft", "сечин"}),
    "NVTK":  ("BBG00475KKY8", "Новатэк",               "нефтегаз",
              {"новатэк", "novatek", "михельсон"}),
    "TATN":  ("BBG004731642", "Татнефть",              "нефтегаз",
              {"татнефть", "tatneft"}),
    "TATNP": ("BBG004731706", "Татнефть п.",            "нефтегаз",
              {"татнефть", "tatneft"}),
    "SNGS":  ("BBG004730JJ5", "Сургутнефтегаз",        "нефтегаз",
              {"сургутнефтегаз", "сургут", "surgutneftegas"}),
    "SNGSP": ("BBG0047315Y7", "Сургутнефтегаз п.",     "нефтегаз",
              {"сургутнефтегаз", "сургут"}),
    "TRNFP": ("BBG00475KHX6", "Транснефть п.",          "нефтегаз",
              {"транснефть", "transneft"}),
    "BANE":  ("BBG004S68758", "Башнефть",              "нефтегаз",
              {"башнефть", "bashneft"}),
    "BANEP": ("BBG004S687B4", "Башнефть п.",            "нефтегаз",
              {"башнефть", "bashneft"}),
    
    "SBER":  ("BBG004730N88", "Сбербанк",              "банки",
              {"сбербанк", "сбер", "sberbank", "греф"}),
    "SBERP": ("BBG004730N96", "Сбербанк п.",            "банки",
              {"сбербанк", "сбер", "sberbank", "греф"}),
    "VTBR":  ("BBG004730ZJ9", "ВТБ",                   "банки",
              {"втб", "vtb", "костин"}),
    "BSPB":  ("BBG0029SNB14", "БСП",                   "банки",
              {"банк санкт-петербург", "бсп", "bspb"}),
    "CBOM":  ("BBG009GSYN76", "МКБ",                   "банки",
              {"московский кредитный банк", "мкб", "mkb"}),
    "MOEX":  ("BBG004S68507", "МосБиржа",              "финансы",
              {"московская биржа", "мосбиржа", "moex exchange"}),
    "T":     ("BBG00QPYJ5H0", "Т-Банк",                "банки",
              {"т-банк", "тинькофф", "t", "tcs", "tcsg", "tinkoff bank"}),
    "SVCB":  ("BBG00F9XX7H4", "Совкомбанк",            "банки",
              {"совкомбанк", "sovcombank"}),
    
    "GMKN":  ("BBG004731489", "Норникель",             "металлы",
              {"норникель", "norilsk", "норильский никель", "потанин"}),
    "CHMF":  ("BBG00475JZZ6", "Северсталь",            "металлы",
              {"северсталь", "severstal", "мордашов"}),
    "NLMK":  ("BBG004S68BH6", "НЛМК",                 "металлы",
              {"нлмк", "nlmk", "новолипецкий"}),
    "MAGN":  ("BBG004S681W1", "ММК",                   "металлы",
              {"ммк", "mmk", "магнитогорский"}),
    "RUAL":  ("BBG008F2T3T2", "РусАл",                 "металлы",
              {"русал", "rusal", "дерипаска"}),
    "ENPG":  ("BBG00F6NK0J8", "Эн+ Груп",              "металлы",
              {"эн+", "en+", "эн плюс", "enplus"}),
    "ALRS":  ("BBG004S68B31", "Алроса",                "горнодобыча",
              {"алроса", "alrosa", "якутские алмазы"}),
    "POLY":  ("BBG004PYF2N3", "Полюс",                 "золото",
              {"полюс", "polyus"}),
    "PLZL":  ("BBG000R607Y3", "Полюс Золото",          "золото",
              {"полюс", "polyus"}),
    "RASP":  ("BBG00475M5R0", "Распадская",            "уголь",
              {"распадская", "raspadskaya"}),
    "MTLR":  ("BBG004S68598", "Мечел",                 "уголь",
              {"мечел", "mechel"}),
    "MTLRP": ("BBG004S68716", "Мечел п.",               "уголь",
              {"мечел", "mechel"}),
    
    "YDEX":  ("BBG006L8G4H1", "Яндекс",               "IT",
              {"яндекс", "yandex", "волож"}),
    "VKCO":  ("BBG00178PGX3", "ВКонтакте",             "IT",
              {"вконтакте", "vk", "mail.ru group"}),
    "POSI":  ("BBG01FD18M82", "Позитив",               "кибербезопасность",
              {"positive technologies", "позитив технолоджис", "posi"}),
    "ASTR":  ("BBG016S3QJ60", "Астра",                 "IT",
              {"группа астра", "astra linux", "ГК астра"}),
    "HEAD":  ("BBG00DHTYPH4", "HeadHunter",            "IT",
              {"headhunter", "хедхантер", "hh.ru"}),
    "CIAN":  ("BBG009S39JX6", "ЦИАН",                  "IT",
              {"циан", "cian"}),
    "MTSS":  ("BBG004S68473", "МТС",                   "телеком",
              {"мтс", "мобильные телесистемы", "mts"}),
    "RTKM":  ("BBG004S681B4", "Ростелеком",            "телеком",
              {"ростелеком", "rostelecom"}),
    "RTKMP": ("BBG004S68696", "Ростелеком п.",          "телеком",
              {"ростелеком", "rostelecom"}),
    
    "MGNT":  ("BBG004RVFCY3", "Магнит",                "ритейл",
              {"магнит", "magnit"}),
    "X5":    ("BBG00JXPFBN0", "X5 Group",              "ритейл",
              {"x5", "x5 group", "пятёрочка", "перекрёсток", "икс5", "five"}),
    "OZON":  ("BBG00Y91R9T3", "Ozon",                  "e-commerce",
              {"озон", "ozon"}),
    "LENT":  ("BBG00264RNXT", "Лента",                 "ритейл",
              {"лента", "lenta"}),
    "MDMG":  ("BBG001M2SC01", "MD Medical",            "медицина",
              {"мать и дитя", "md medical", "mdmg"}),
    "FIXR":  ("BBG00ZHCX1X2", "Fix Price",             "ритейл",
              {"fix price", "фикс прайс", "fixr"}),
    
    "FEES":  ("BBG00475K6C3", "ФСК ЕЭС",              "энергетика",
              {"фск", "россети", "фск еэс"}),
    "HYDR":  ("BBG00475K2X9", "РусГидро",              "энергетика",
              {"русгидро", "rushydro"}),
    "IRAO":  ("BBG004S68829", "Интер РАО",             "энергетика",
              {"интер рао", "inter rao"}),
    "OGKB":  ("BBG004S686G4", "ОГК-2",                "энергетика",
              {"огк-2", "ogk-2", "огк2"}),
    "MSNG":  ("BBG004S686W0", "Мосэнерго",             "энергетика",
              {"мосэнерго", "mosenergo"}),
    "TGKA":  ("BBG004S68C23", "ТГК-1",                "энергетика",
              {"тгк-1", "тгк1", "tgk-1"}),
    
    "AFLT":  ("BBG004S683W7", "Аэрофлот",              "транспорт",
              {"аэрофлот", "aeroflot"}),
    "FLOT":  ("BBG000R04X57", "Совкомфлот",            "транспорт",
              {"совкомфлот", "sovcomflot", "scf group"}),
    
    "PIKK":  ("BBG004S68BF0", "ПИК",                   "девелопмент",
              {"пик", "pik group", "гк пик"}),
    "SMLT":  ("BBG005D1WCQ1", "Самолёт",               "девелопмент",
              {"самолёт", "samolet"}),
    "LSRG":  ("BBG0040F7B78", "ЛСР",                   "девелопмент",
              {"лср", "lsr group"}),
    "ETLN":  ("BBG00475JZY3", "Эталон",                "девелопмент",
              {"эталон", "etalon group"}),
    
    "PHOR":  ("BBG004S689R0", "ФосАгро",               "химия",
              {"фосагро", "phosagro"}),
    "KAZT":  ("BBG004S68614", "КуйбышевАзот",          "химия",
              {"куйбышевазот", "казань азот"}),
    "NKNC":  ("BBG004S681N6", "Нижнекамскнефтехим",    "химия",
              {"нижнекамскнефтехим", "нкнх"}),
    
    "SGZH":  ("BBG0100R9963", "Сегежа",                "лесопромышленность",
              {"сегежа", "segezha"}),
    "UWGN":  ("BBG008HD3V85", "ОВК",                   "машиностроение",
              {"объединённая вагонная", "овк", "uwgn"}),
    "GCHE":  ("BBG000RP9B63", "Черкизово",             "АПК",
              {"черкизово", "cherkizovo"}),
    "SFIN":  ("BBG00HGDC7N7", "ЭсЭфАй",               "финансы",
              {"сфи", "эсэфай", "sfin"}),
    "MFGS":  ("BBG004S68BR5", "Славнефть-Мегионнефтегаз", "нефтегаз",
              {"мегионнефтегаз", "мегион", "славнефть", "megionneftegaz"}),
    "RAGR":  ("BBG007N0Z367", "РусАгро",               "АПК",
              {"РусАгро", "Rusagro"}),
}

CANONICAL_ALIASES = {
    "TCSG":   "T",
    "TCS":    "T",
    "FIXR":   "FIXP",
    "FIXRU":  "FIXP",
    "VKRU":   "VKCO",
    "CNRU":   "CIAN",
    "OZONRU": "OZON",
    "YDEXRU": "YDEX",
    "AGRO":   "RAGR",
    "RARG":   "RAGR",
    "POLY":   "PLZL",
}

def normalize_ticker(ticker: str) -> str:
    """Приводит дублирующие тикеры к единому каноническому коду."""
    t = (ticker or "").upper().strip()
    return CANONICAL_ALIASES.get(t, t)

# === ПРОФИЛИ АКЦИЙ MOEX (Tier 1, Tier 2, Tier 3) ===
INSTRUMENT_PROFILES: dict[str, dict] = {
    "SBER":  {"tier": 1, "min_trend": 65, "min_vol_percentile": 50, "news_weight": 1.0},
    "SBERP": {"tier": 1, "min_trend": 65, "min_vol_percentile": 50, "news_weight": 1.0},
    "GAZP":  {"tier": 1, "min_trend": 65, "min_vol_percentile": 50, "news_weight": 1.2},
    "LKOH":  {"tier": 1, "min_trend": 65, "min_vol_percentile": 50, "news_weight": 1.0},
    "ROSN":  {"tier": 1, "min_trend": 65, "min_vol_percentile": 50, "news_weight": 1.0},
    "NVTK":  {"tier": 1, "min_trend": 65, "min_vol_percentile": 50, "news_weight": 1.1},
    "YDEX":  {"tier": 1, "min_trend": 65, "min_vol_percentile": 50, "news_weight": 1.0},
    "T":     {"tier": 1, "min_trend": 65, "min_vol_percentile": 50, "news_weight": 1.0},
    "GMKN":  {"tier": 1, "min_trend": 65, "min_vol_percentile": 50, "news_weight": 1.1},
    "PLZL":  {"tier": 1, "min_trend": 65, "min_vol_percentile": 50, "news_weight": 1.2},
}

FUTURES = {
    "SiU6":  ("FUTSI0926000", "Доллар/Рубль (Si)",    "валюта",   1.0,    1000),  
    "EuU6":  ("FUTEU0926000", "Евро/Рубль (Eu)",      "валюта",   1.0,    1000),
    "RiU6":  ("FUTRI0926000", "Индекс РТС (Ri)",      "индекс",   10.0,   1),
    "MXU6":  ("FUTMX0926000", "Индекс MOEX (MIX)",    "индекс",   0.25,   1),
    "BRU6":  ("FUTBR0926000", "Нефть Brent (BR)",     "товар",    0.01,   10),
    "GDU6":  ("FUTGD0926000", "Золото (Gold)",         "товар",    0.1,    1),
    "NGU6":  ("FUTNG0926000", "Природный газ (NG)",    "товар",    0.001,  1),
    "SRU6":  ("FUTSR0926000", "Серебро (Silver)",      "товар",    0.01,   1),
    "SBU6":  ("FUTSB0926000", "Сбербанк (SBER)",      "акция",    1.0,    100),
    "GZU6":  ("FUTGZ0926000", "Газпром (GAZR)",        "акция",    1.0,    100),
    "LKU6":  ("FUTLK0926000", "Лукойл (LKOH)",         "акция",    1.0,    10),
    "GKU6":  ("FUTGK0926000", "Норникель (GMKN)",      "акция",    1.0,    10),
    "RNU6":  ("FUTRN0926000", "Роснефть (ROSN)",       "акция",    1.0,    100),
    "NKU6":  ("FUTNK0926000", "Новатэк (NVTK)",        "акция",    1.0,    10),
    "VBU6":  ("FUTVB0926000", "ВТБ (VTBR)",            "акция",    0.5,    10000),
    "MNU6":  ("FUTMN0926000", "МТС (MTSS)",            "акция",    1.0,    100),
    "AFU6":  ("FUTAF0926000", "Аэрофлот (AFLT)",       "акция",    1.0,    1000),
}

_instrument_currency: dict[str, str] = {}  
_FUT_PLACEHOLDER_FIGIS = {v[0] for v in FUTURES.values()}      # v51: исходные заглушки из кода (реальные FIGI подставляет fetch_nearest_futures)

def _is_placeholder_figi(figi) -> bool:
    return (not figi) or figi in _FUT_PLACEHOLDER_FIGIS

FUT_ROLL_DAYS = 5                       # v46: за сколько дней до экспирации переходим на следующий контракт
FUT_LIVE_TICKER: dict = {}               # v46: ключ словаря (например RNU6) -> реальный текущий тикер (RNZ6)

def fut_label(code: str) -> str:
    return FUT_LIVE_TICKER.get(code, code)

FUTURES_USD_PRICED = {"BRU6", "NGU6", "GDU6", "SRU6"}  
FUT_CONVERT_USD = os.getenv("FUT_CONVERT_USD", "1") != "0"      # 0 = показывать долларовые фьючерсы в долларах (как котируются на бирже), везде
for _fut_code in FUTURES_USD_PRICED:
    if _fut_code in FUTURES and FUT_CONVERT_USD:
        _instrument_currency[FUTURES[_fut_code][0]] = "usd"

def load_futures_watchlist() -> list[str]:
    try:
        data = _load_json(RK_FUT_WL, FUTURES_WATCHLIST_FILE, [])
        return [t for t in data if t in FUTURES] or ["SiU6", "RiU6", "BRU6", "GDU6", "SBU6", "GZU6"]
    except Exception:
        return ["SiU6", "RiU6", "BRU6", "GDU6", "SBU6", "GZU6"]

def save_futures_watchlist(tickers: list[str]):
    _save_json(RK_FUT_WL, FUTURES_WATCHLIST_FILE, tickers)

SECTOR_KEYWORDS = {
    "нефтегаз":        ["нефть", "газ", "brent", "urals", "опек", "opec", "экспорт нефти",
                        "пошлина нефть", "санкции нефть", "нефтяные"],
    "металлы":         ["сталь", "алюминий", "никель", "медь", "metal", "экспорт металл",
                        "пошлина металл", "санкции металл"],
    "банки":           ["ключевая ставка", "цб рф", "ставка", "ипотека", "резервы", "прибыль банк"],
    "IT":              ["it", "технологии", "санкции it", "импортозамещение"],
    "золото":          ["золото", "gold", "драгметалл"],
    "энергетика":      ["электроэнергия", "тариф", "энергосбыт"],
    "девелопмент":     ["ипотека", "льготная ипотека", "недвижимость", "строительство"],
    "ритейл":          ["ритейл", "торговля", "потребительский"],
    "telecom":         ["связь", "телеком", "5g", "тариф связь"],
    "транспорт":       ["транспорт", "авиация", "санкции авиа", "фрахт"],
    "горнодобыча":     ["алмазы", "добыча", "санкции добыча"],
    "уголь":           ["уголь", "coal", "экспорт уголь"],
    "лесопромышленность": ["лес", "целлюлоза", "бумага", "лесозаготовка"],
    "e-commerce":      ["электронная торговля", "маркетплейс", "онлайн торговля"],
    "финансы":         ["биржа", "торги", "ликвидность рынок"],
}

MARKET_KEYWORDS = [
    "цб рф", "ключевая ставка", "минфин", "минэкономразвития",
    "санкции", "нефть", "газ", "курс рубля", "рубль",
    "дивиденды", "байбек", "buyback", "допэмиссия", "сделка слияние",
    "ввп россия", "инфляция россия",
]

MOEX_HOLIDAYS_2026 = {
    "2026-01-01", "2026-01-02", "2026-01-05", "2026-01-06", "2026-01-07",
    "2026-01-08", "2026-01-09",  
    "2026-02-23",                 
    "2026-03-09",                 
    "2026-05-01", "2026-05-04",   
    "2026-05-11",                 
    "2026-06-12",                 
    "2026-11-04",                 
    "2026-12-31",                 
}

_MOEX_EXTRA_HOLIDAYS = {x.strip() for x in os.getenv("MOEX_EXTRA_HOLIDAYS", "").split(",") if x.strip()}   # YYYY-MM-DD через запятую

def _moex_holidays_approx(year: int) -> set:
    """Приближённый календарь для года без явного списка: 1-8 янв, 23 фев, 8 мар, 1 мая, 9 мая, 12 июн, 4 ноя, 31 дек;
    выпавшее на сб/вс (кроме января) переносится на понедельник. Правительственные переносы рабочих дней не знает -
    точные даты добавляйте через MOEX_EXTRA_HOLIDAYS."""
    out = set()
    fixed = [(1, d) for d in range(1, 9)] + [(2, 23), (3, 8), (5, 1), (5, 9), (6, 12), (11, 4), (12, 31)]
    for m, d in fixed:
        dt = datetime(year, m, d)
        out.add(dt.strftime("%Y-%m-%d"))
        if m != 1 and dt.weekday() >= 5:
            out.add((dt + timedelta(days=7 - dt.weekday())).strftime("%Y-%m-%d"))
    return out

def is_trading_day_moex() -> bool:
    """Возвращает True если MOEX сегодня торгует (учитывает праздники)."""
    now_msk = datetime.now(timezone.utc).astimezone(timezone(timedelta(hours=3)))
    if now_msk.weekday() >= 5:
        return False

    date_str = now_msk.strftime("%Y-%m-%d")

    if now_msk.year != 2026:
        if not getattr(is_trading_day_moex, "_year_mismatch_logged", False):
            logger.warning(f"is_trading_day_moex: явного списка праздников на {now_msk.year} нет - используется приближённый календарь "
                           f"(см. _moex_holidays_approx). Уточните даты через MOEX_EXTRA_HOLIDAYS.")
            is_trading_day_moex._year_mismatch_logged = True
        return date_str not in _moex_holidays_approx(now_msk.year) and date_str not in _MOEX_EXTRA_HOLIDAYS

    return date_str not in MOEX_HOLIDAYS_2026 and date_str not in _MOEX_EXTRA_HOLIDAYS

def _get_futures_suffix() -> str:
    """Возвращает актуальный суффикс фьючерса (M6, U6, Z6, H7...) по текущей дате."""
    now = datetime.now(timezone.utc).astimezone(timezone(timedelta(hours=3)))
    year2 = str(now.year)[-2:]
    
    month = now.month
    day   = now.day
    if month <= 3 and not (month == 3 and day > 15):
        return f"H{year2}"   
    elif month <= 6 and not (month == 6 and day > 15):
        return f"M{year2}"   
    elif month <= 9 and not (month == 9 and day > 15):
        return f"U{year2}"   
    elif month <= 12 and not (month == 12 and day > 15):
        return f"Z{year2}"   
    else:
        
        next_year = str(now.year + 1)[-2:]
        return f"H{next_year}"

def get_active_futures_code(base: str) -> str:
    """Возвращает актуальный код фьючерса: Si → SiM6 (или SiU6 после экспирации)."""
    suffix = _get_futures_suffix()
    return f"{base}{suffix}"

FUTURES_BASE_ASSET = {
    "SBU6": "SBER",  "GZU6": "GAZP",  "LKU6": "LKOH",
    "GKU6": "GMKN",  "RNU6": "ROSN",  "NKU6": "NVTK",
    "AFU6": "AFLT",  "MNU6": "MTSS",  "VBU6": "VTBR",
}
FUTURES_CORR_GROUPS = [
    {"MXU6", "RiU6"},                          
    {"SiU6", "EuU6"},                          
    {"BRU6", "NGU6"},                          
    {"GDU6", "SRU6"},                          
    {"SBU6", "GZU6", "LKU6", "GKU6",
     "RNU6", "NKU6", "AFU6", "MNU6", "VBU6"}, 
]

def filter_correlated_futures(sigs: list) -> tuple[list, list]:
    """
    Возвращает (лучшие, коррелирующие).
    Из каждой группы берём только сигнал с лучшим скором.
    Остальные - в 'смотри также'.
    """
    used    = set()
    best    = []
    also    = []
    
    sorted_sigs = sorted(sigs, key=lambda x: -x["tech_score"])
    for s in sorted_sigs:
        ticker = s["ticker"]
        
        group = next((g for g in FUTURES_CORR_GROUPS if ticker in g), None)
        if group is None:
            best.append(s)
            continue
        
        group_key = (frozenset(group), s["tech_signal"])
        if group_key not in used:
            used.add(group_key)
            best.append(s)
        else:
            also.append(s)
    return best, also

TF_MAP = {
    "5m":  ("CANDLE_INTERVAL_5_MIN",      5,  300),
    "15m": ("CANDLE_INTERVAL_15_MIN",    15,  300),
    "1h":  ("CANDLE_INTERVAL_HOUR",      60,  200),
    "4h":  ("CANDLE_INTERVAL_4_HOUR",   240,  150),
    "1d":  ("CANDLE_INTERVAL_DAY",     1440,  300),
    "1w":  ("CANDLE_INTERVAL_WEEK",   10080,  100),
}
DEFAULT_TF = "15m"
INTRADAY_TFS = {"5m", "15m", "1h"}

TIME_EXIT_MAP = {
    "5m":  60,    
    "15m": 120,   
    "1h":  240,   
    "4h":  960,   
    "1d":  2880,  
}

TRADE_MODES = {
    "low": {
        "label": "🟢 LOW (консерватив)",
        # 🟢 Раньше здесь были rsi_oversold/rsi_overbought/min_vol_ratio/
        # min_score/personality - ни одно из этих полей НИГДЕ не читалось,
        # реальные пороги брались только из get_instrument_profile(tier).
        # Режим влиял только на подпись в заголовке сообщения. Теперь режим
        # реально сдвигает пороги гейтов в compute_tech_score: LOW - строже
        # (сложнее пройти все 3 гейта), HARD - мягче (легче пройти).
        "trend_adj": 10,            # +10 к порогу min_trend (строже)
        "vol_percentile_adj": 10,   # +10 к порогу min_vol_percentile (строже)
        "exec_min_adj": 10,         # +10 к порогу exec_score (строже)
        "ext_adj": -0.3,            # строже к растянутости цены
        "rvol_adj": 0.3,
    },
    "mid": {
        "label": "🟡 MID (баланс)",
        "trend_adj": 0,
        "vol_percentile_adj": 0,
        "exec_min_adj": 0,
        "ext_adj": 0.0,
        "rvol_adj": 0.0,
    },
    "hard": {
        "label": "🔴 HARD (агрессив)",
        "trend_adj": -10,           # -10 к порогу min_trend (легче пройти)
        "vol_percentile_adj": -15,  # -15 к порогу min_vol_percentile (легче пройти)
        "exec_min_adj": -10,        # -10 к порогу exec_score (легче пройти)
        "ext_adj": 0.4,             # терпимее к растянутости цены
        "rvol_adj": -0.3,
    },
}

_cache: dict = {}
_news_cache: dict = {}
_pending_trades: dict = {}  

class _TinkoffRateLimiter:
    """
    Превентивный rate-limiter для запросов к Tinkoff API - распределяет
    запросы по времени равномерными слотами, а не token bucket с общим
    окном. Раньше защита была только реактивной (retry после получения
    429 в _analyze_with_semaphore) - семафор ограничивает лишь
    ОДНОВРЕМЕННОСТЬ запросов (5 параллельно), а не их ЧАСТОТУ. При скане
    30 тикеров, где каждый делает 6-7 запросов GetCandles (текущий ТФ +
    MTF 15m/1h/4h + дневные для HVN), расчётный пик - порядка 700+
    запросов/минуту, заметно выше официального лимита в 120/минуту на
    метод (T-Bank Dev Portal, лимитная политика).

    ВАЖНО - почему именно интервальные слоты, а не token bucket с окном:
    Первая версия держала список timestamps за последние 60 секунд и
    ждала "пока освободится окно" - но при параллельных запросах (семафор
    из 5, много тикеров) ВСЕ ожидающие корутины вычисляли одинаковый wait
    относительно одной и той же самой старой метки и просыпались massово
    ОДНОВРЕМЕННО, мгновенно повторно упираясь в лимит и снова блокируя
    друг друга по цепочке. Экспериментально: 20 запросов при лимите 5/мин
    занимали 180+ секунд вместо ожидаемых ~70, и это было прямой причиной
    того, что скан не укладывался в 5-минутный таймаут scanner_loop и
    обрывался без единого сигнала.

    Текущий подход: каждый вызов атомарно резервирует свой персональный
    следующий слот времени (под локом, без sleep внутри), затем спит
    ТОЛЬКО свой точный интервал вне лока - без общих window-пересчётов и
    без массовых одновременных пробуждений. Реалистичный сценарий (210
    запросов, лимит 100/мин) укладывается в ~125 секунд равномерно, без
    каскадных пиков.
    """
    def __init__(self, max_per_minute: int = 100):
        self.min_interval = 60.0 / max_per_minute
        self._next_slot = 0.0
        self._lock = asyncio.Lock()  # 🟢 создаём сразу, а не лениво - без гонки при параллельных первых acquire()

    async def acquire(self):
        async with self._lock:
            now = time.time()
            slot = max(now, self._next_slot)
            self._next_slot = slot + self.min_interval
            wait = slot - now
        if wait > 0:
            await asyncio.sleep(wait)

_tinkoff_rate_limiter = _TinkoffRateLimiter(max_per_minute=100)
# Отдельная очередь для автоторговли: ордера, стопы и цены открытых позиций не должны стоять в одной FIFO-очереди со сканом свечей (до ~125 с).
_at_rate_limiter = _TinkoffRateLimiter(max_per_minute=80)

class _AIRateLimiter:
    """
    Асинхронный rate-limiter для AI-вызовов (Gemini/Groq/OpenRouter).
    Использует asyncio.sleep, не замораживая потоки пула ThreadPoolExecutor.
    """
    def __init__(self, max_per_minute: int = 10):
        self.min_interval = 60.0 / max_per_minute
        self._next_slot = 0.0
        self._lock = asyncio.Lock()  # 🟢 создаём сразу, а не лениво

    async def acquire(self):
        async with self._lock:
            now = time.time()
            slot = max(now, self._next_slot)
            self._next_slot = slot + self.min_interval
            wait = slot - now
        if wait > 0:
            await asyncio.sleep(wait)

_ai_rate_limiter = _AIRateLimiter(max_per_minute=10)


def _cleanup_pending_trades():
    """Удаляем записи старше 30 минут."""
    cutoff = time.time() - 1800
    expired = [k for k, v in _pending_trades.items() if v.get("ts", 0) < cutoff]
    for k in expired:
        del _pending_trades[k]

def _gen_pending_key() -> str:
    """Уникальный короткий ключ для callback_data кнопки 'Войти'.

    Раньше ключ строился как f'{ticker}_{direction}_{timestamp}' и обрезался
    до 20 символов (а в части мест — вообще без timestamp, только
    ticker_direction). При двух сигналах по одному тикеру/направлению
    подряд это давало РЕАЛЬНУЮ коллизию: новая запись в _pending_trades
    перезатирала старую по тому же ключу, и кнопка на уже отправленном
    СТАРОМ сообщении при нажатии открывала сделку с параметрами (цена/SL/TP)
    от НОВОГО сигнала, а не от того, что видел пользователь на экране.
    uuid4 практически исключает коллизию и не требует кодировать в ключе
    ticker/direction/время - вся информация и так лежит в самом словаре."""
    return uuid.uuid4().hex[:16]

_http_session: aiohttp.ClientSession | None = None

def _get_http_session() -> aiohttp.ClientSession:
    """Возвращает единую HTTP-сессию с полной проверкой SSL через доверенный
    контекст (certifi + сертификаты Минцифры, см. _build_trusted_ssl_context).
    ВАЖНО: проверка сертификата НЕ отключается (ssl=False) - в запросах к
    Tinkoff передаётся боевой токен, отключение проверки открыло бы дорогу
    к MITM-перехвату токена."""
    global _http_session
    if _http_session is None or _http_session.closed:
        timeout = aiohttp.ClientTimeout(total=15)
        connector = aiohttp.TCPConnector(ssl=_TRUSTED_SSL_CTX)
        _http_session = aiohttp.ClientSession(
            timeout=timeout,
            connector=connector,
            headers={"User-Agent": "Mozilla/5.0 (compatible; MOEXBot/1.0)"},
        )
    return _http_session

import redis as redis_lib

REDIS_URL = os.getenv("REDIS_URL", "")
_redis: redis_lib.Redis | None = None

def _get_redis() -> redis_lib.Redis | None:
    global _redis
    if _redis is not None:
        return _redis
    if not REDIS_URL:
        return None
    try:
        _redis = redis_lib.from_url(REDIS_URL, decode_responses=True, socket_timeout=5)
        _redis.ping()
        logger.info("Redis connected OK")
        return _redis
    except Exception as e:
        logger.warning(f"Redis connect failed: {e} - using local files")
        _redis = None
        return None

def _rget(key: str) -> str | None:
    r = _get_redis()
    if r:
        try:
            return r.get(key)
        except Exception as e:
            logger.warning(f"Redis GET {key}: {e}")
    return None

def _rset(key: str, value: str) -> bool:
    r = _get_redis()
    if r:
        try:
            r.set(key, value)
            return True
        except Exception as e:
            logger.warning(f"Redis SET {key}: {e}")
    return False

def _load_json(key: str, file_path: Path, default):
    """Загружает JSON из Redis (приоритет) или файла (fallback)."""
    raw = _rget(key)
    if raw:
        try:
            return json.loads(raw)
        except Exception:
            pass
    if file_path and file_path.exists():
        try:
            return json.loads(file_path.read_text())
        except Exception:
            pass
    return default

def _save_json(key: str, file_path: Path | None, data) -> None:
    """Сохраняет JSON в Redis И в файл (если путь задан)."""
    raw = json.dumps(data, ensure_ascii=False, indent=2)
    _rset(key, raw)
    if file_path:
        try:
            file_path.write_text(raw)
        except Exception:
            pass

def _rpush_log(key: str, entry: dict, max_len: int = 5000) -> None:
    """Добавляет запись в Redis-список (LPUSH) и обрезает до max_len.
    Не перезаписывает весь лог - атомарная операция, дешёвая по памяти."""
    r = _get_redis()
    if not r:
        return
    try:
        r.lpush(key, json.dumps(entry, ensure_ascii=False))
        r.ltrim(key, 0, max_len - 1)
    except Exception as e:
        logger.warning(f"Redis LPUSH {key}: {e}")

def _lrange_log(key: str, count: int = 1000) -> list[dict]:
    """Читает последние `count` записей лога (новые первыми)."""
    r = _get_redis()
    if not r:
        return []
    try:
        raw_items = r.lrange(key, 0, count - 1)
        out = []
        for raw in raw_items:
            try:
                out.append(json.loads(raw))
            except Exception:
                continue
        return out
    except Exception as e:
        logger.warning(f"Redis LRANGE {key}: {e}")
        return []

RK_SIGNAL_OUTCOMES = "moex:signal_outcomes"  

def _pending_outcomes_add(signal_id: str, data: dict) -> None:
    """Регистрирует сигнал для отложенной проверки исхода."""
    try:
        _sh_on_signal(signal_id, data)          # единая статистика (идемпотентно по signal_id)
    except Exception:
        pass
    r = _get_redis()
    if not r:
        return
    try:
        r.hset(RK_SIGNAL_OUTCOMES, signal_id, json.dumps(data, ensure_ascii=False))
    except Exception as e:
        logger.warning(f"_pending_outcomes_add {signal_id}: {e}")

def _pending_outcomes_get_all() -> dict[str, dict]:
    """Возвращает все ещё не проверенные (pending) исходы."""
    r = _get_redis()
    if not r:
        return {}
    try:
        raw = r.hgetall(RK_SIGNAL_OUTCOMES)
        out = {}
        for k, v in raw.items():
            try:
                out[k] = json.loads(v)
            except Exception:
                continue
        return out
    except Exception as e:
        logger.warning(f"_pending_outcomes_get_all: {e}")
        return {}

def _pending_outcomes_remove(signal_id: str) -> None:
    """Удаляет проверенный сигнал из pending - он либо разрешился, либо устарел."""
    r = _get_redis()
    if not r:
        return
    try:
        r.hdel(RK_SIGNAL_OUTCOMES, signal_id)
    except Exception as e:
        logger.warning(f"_pending_outcomes_remove {signal_id}: {e}")

RK_OUTCOME_STATS = "moex:outcome_stats"  
RK_AI_MEMORY = "moex:ai_memory"

def _outcome_stats_append(entry: dict) -> None:
    _rpush_log(RK_OUTCOME_STATS, entry, max_len=2000)

RK_LAST_DECISION = "moex:last_decision"  # последний decision_log по тикеру - для /why

def _save_last_decision(ticker: str, decision_log: list[dict], filter_status: str) -> None:
    """Сохраняет последний decision_log по тикеру - чтобы /why <ticker> мог
    ответить 'почему бот принял такое решение' даже если сигнал ещё не
    закрылся (или не стал сделкой вообще)."""
    r = _get_redis()
    if not r:
        return
    try:
        payload = {"decision_log": decision_log, "filter_status": filter_status,
                   "ts": datetime.now(timezone.utc).isoformat(timespec="seconds")}
        r.hset(RK_LAST_DECISION, ticker.upper(), json.dumps(payload, ensure_ascii=False))
    except Exception as e:
        logger.warning(f"_save_last_decision {ticker}: {e}")

def _load_last_decision(ticker: str) -> dict | None:
    r = _get_redis()
    if not r:
        return None
    try:
        raw = r.hget(RK_LAST_DECISION, ticker.upper())
        return json.loads(raw) if raw else None
    except Exception as e:
        logger.warning(f"_load_last_decision {ticker}: {e}")
        return None

RK_TRADES    = "moex:trades"
RK_WATCHLIST = "moex:watchlist"
RK_CALENDAR  = "moex:calendar"
RK_FIGI      = "moex:figi"
RK_FUT_WL    = "moex:futures_watchlist"
RK_FUT_EXP   = "moex:futures_expiry"
RK_CHAT_DATA = "moex:chat_data"
RK_SETTINGS  = "moex:settings"
RK_LAST_EOD  = "moex:last_eod_date"
RK_SECTOR_MODIFIERS = "moex:sector_modifiers"  
RK_TICKER_FACTS      = "moex:ticker_facts"  # факты по конкретной компании со сроком действия (дивиденды, байбек, допэмиссия и т.д.)

def _safe_redis_cleanup() -> None:
    """Удаляет старые ключи Redis, сохранённые как string, чтобы новые hset/lpush не падали с WRONGTYPE."""
    r = _get_redis()
    if not r:
        return
    hash_keys = [
        RK_CHAT_DATA,
        RK_SECTOR_MODIFIERS,
        RK_SIGNAL_OUTCOMES,
    ]
    list_keys = [
        RK_OUTCOME_STATS,
        RK_SIGNAL_LOG,
    ]
    for key in hash_keys + list_keys:
        try:
            if r.exists(key) and r.type(key) == "string":
                r.delete(key)
                logger.warning(f"Redis cleanup: удалён устаревший ключ {key}")
        except Exception as exc:
            logger.debug(f"Redis cleanup check {key}: {exc}")
    # Очистка старых секторальных модификаторов (сгенерированных старой AI-логикой)
    # 🟢 Раньше здесь не было флага "уже выполнено" - этот блок безусловно
    # удалял ВСЕ секторальные модификаторы при КАЖДОМ старте бота (то есть
    # при каждом деплое), а не один раз как задумывалось миграцией. Из-за
    # этого выходной брифинг после любого редеплоя внезапно "терял" весь
    # накопленный за день секторальный фон, хотя данные были в порядке -
    # их просто стирали при старте до того, как брифинг успевал их прочитать.
    MIGRATION_FLAG_KEY = "moex:migrations:sector_modifiers_v2_cleared"
    try:
        if not r.exists(MIGRATION_FLAG_KEY):
            if r.exists(RK_SECTOR_MODIFIERS) and r.type(RK_SECTOR_MODIFIERS) == "hash":
                old_mods = r.hgetall(RK_SECTOR_MODIFIERS)
                if old_mods:
                    r.delete(RK_SECTOR_MODIFIERS)
                    logger.warning(f"Redis cleanup: удалены все {len(old_mods)} старых sector_modifiers (новая логика SECTOR_KEYS)")
            r.set(MIGRATION_FLAG_KEY, "1")
    except Exception:
        pass
    logger.info("Redis cleanup: проверка старых ключей завершена")


ALL_SECTORS = {
    "нефтегаз", "банки", "финансы", "металлы", "горнодобыча", "золото",
    "уголь", "IT", "телеком", "ритейл", "e-commerce", "энергетика",
    "транспорт", "девелопмент", "химия", "лесопромышленность",
    "машиностроение", "АПК", "кибербезопасность", "медицина", "валюта",
}
BOT_SETTINGS_DEFAULTS: dict[str, float] = {
    "news_max_age_min":          120,  
    "news_max_age_liquid_min":   30,   
    "min_tech_score_confirmed":  61,   
    "sl_min_risk_pct":           1.0,  
    "sl_max_risk_pct":           3.0,  
    "time_exit_loss_threshold":  -1.5, 
    "time_exit_tp1_progress":    30,   
    "pump_dump_vol_ratio":       3.0,  
    "news_dedup_similarity":     80,   
    "partial_tp1_pct":           50,   
    "partial_tp2_pct":           25,
    # ── v35: качество входа и интрадей ──
    "max_ext_atr":               1.2,  # макс. отрыв цены от VWAP/EMA20 в ATR (0 = выкл)
    "max_candle_range_atr":      1.8,  # макс. размер сигнальной свечи в ATR (0 = выкл)
    "max_daily_atr_progress":    85,   # макс. % среднедневного хода, уже пройденного в сторону сигнала (0 = выкл)
    "price_drift_max_atr":       0.3,  # макс. уход цены от сигнала до отправки, ATR (0 = выкл)
    "pullback_enabled":          1,    # 1 = ждать откат вместо входа в догонку
    "pullback_ttl_min":          45,   # сколько минут ждать откат
    "shorts_regime_mode":        2,    # 0 = шорты всегда; 1 = не против bull IMOEX; 2 = только при bear IMOEX
    "intraday_only":             1,    # 1 = все сделки закрываются в конце сессии (без переноса)
    "time_stop_candles":         5,    # тайм-стоп: свечей без прогресса (0 = выкл)
    "time_stop_min_r":           0.3,  # ...прогресс меньше стольки R -> выход
    # ── v35: автоторговля (режим вкл/выкл - кнопкой в /autotrade, по умолчанию ВЫКЛ) ──
    "autotrade_max_positions":     5,      # макс. одновременных позиций
    "autotrade_position_rub":      5500,   # целевой размер позиции, ₽
    "autotrade_position_max_rub":  6000,   # потолок размера позиции, ₽
    "autotrade_max_leverage":      3.5,    # потолок суммарной позиции / капитал (реальный потолок задаёт маржа брокера)
    "autotrade_margin_buffer_pct": 5.0,    # свободная маржа, которую оставляем после входа, % капитала
    "autotrade_max_risk_pct":      2.0,    # макс. риск одной сделки (до стопа), % капитала
    "autotrade_daily_loss_pct":    3.0,    # дневной лимит убытка, % капитала (0.5-10; 0 не принимается, чтобы случайно не отключить защиту)
    "autotrade_min_score":         65,     # мин. tech_score для автовхода
    "autotrade_entry_slip_pct":    0.15,   # запас лимитной цены входа над рынком, %
    "autotrade_flat_before_clearing": 1,   # 1 = закрывать позиции основной сессии до клиринга 18:45
    "fut_sl_min_risk_pct":        0.3,    # фьючерсы: минимальный стоп, % (у акций 1%: для фьючерсов недостижимо)
    "fut_sl_max_risk_pct":        1.2,    # фьючерсы: максимальный стоп, %
    "autotrade_max_per_sector":   2,       # макс. одновременных позиций в одном секторе (0 = без лимита)
    "autotrade_fee_pct":          0.05,   # комиссия брокера за сторону, % (для оценки P&L; сверьте с тарифом)
    "autotrade_min_tp_cost_ratio": 3.0,    # TP1 должен быть не меньше N× круговых издержек (0 = выкл)
    "autotrade_killswitch_n":      30,     # kill-switch: окно последних сделок (0 = выкл, мин. 10, макс. 200)
    "autotrade_killswitch_min_avg_pct": -0.10,  # kill-switch: пауза входов, если средний результат окна ниже, %
    "autotrade_dry_equity":        10000,  # виртуальный капитал пробного режима, ₽
    "autotrade_size_by_margin":    1,      # 1 = размер позиции от покупательной способности (капитал × плечо), 0 = фиксированная сумма
    "autotrade_margin_use_pct":    90,     # какую долю покупательной способности распределять между позициями, %
    "autotrade_live_margin":       0,      # 1 = в БОЕВОМ режиме тоже считать размер от маржи (по умолчанию выкл: реальные деньги)
    # ── v37: интрадей под рынок РФ ──
    "catalyst_required":           0,      # v53: 0 = катализатор усиливает ранг сигнала, но не блокирует; 1 = «нет драйвера - нет сделки»
    "min_catalyst_score":          35,     # порог катализатора, 0-100
    "priced_in_max_atr":           1.2,    # новость «уже в цене», если цена прошла больше ATR с момента публикации
    "driver_mode":                 1,      # 0 выкл / 1 запрет сделки против драйвера (Brent, USD/RUB, золото)
    "rvol_min":                    1.5,    # мин. объём относительно ОБЫЧНОГО для этого времени суток (RVOL)
    "min_atr_pct":                 0.30,   # мин. ATR 15m, % цены (тихие бумаги не торгуем)
    "min_tp1_pct":                 0.5,    # мин. расстояние до TP1, % цены
    "viab_range_mult":             1.5,    # остаток хода дня должен быть >= N x расстояния до TP1
    # ── v38: новостной движок ──
    "news_engine_v2":              1,      # 1 = новостной движок v2; 0 = прежняя реализация (откат)
    "news_llm_enabled":            1,      # 1 = ИИ проверяет важные/спорные новости (строгая схема + цитата)
    "news_llm_per_hour":           60,     # лимит ИИ-проверок новостей в час
    "entry_not_before_min":        600,    # не открывать НОВЫЕ позиции раньше (минуты от полуночи МСК): 600 = 10:00, 0 = выкл
    "tp1_r_mult":                  0,      # TP1 = N x стоп (0 = по уровням, как раньше). TP2/TP3 - ниже; 0 = 2x и 3.5x от TP1
    "tp2_r_mult":                  0,
    "tp3_r_mult":                  0,   
    # ── v53: квота и ранжирование технических сигналов ──
    "daily_signal_cap":            5,      # макс. технических сигналов в день (0 = без лимита)
    "signals_per_scan":            2,      # макс. сигналов за один скан, лучшие по рангу (0 = как раньше, до 5)
    "pb_notify":                   1,      # 1 = присылать сообщения теневого движка отката (shadow pb1)
}

BOT_SETTINGS_LABELS: dict[str, str] = {
    "news_max_age_min":         "Макс. возраст новости (2-й эшелон), мин",
    "news_max_age_liquid_min":  "Макс. возраст новости (ликвидные), мин",
    "min_tech_score_confirmed": "Мин. tech_score для CONFIRMED",
    "sl_min_risk_pct":          "Минимальный риск SL, %",
    "sl_max_risk_pct":          "Максимальный риск SL, %",
    "time_exit_loss_threshold": "Порог убытка для закрытия по таймауту, %",
    "time_exit_tp1_progress":   "Мин. прогресс к TP1 для продолжения удержания, %",
    "pump_dump_vol_ratio":      "Множитель объёма для памп/дамп детектора",
    "news_dedup_similarity":    "Похожесть заголовков для дедупликации новостей, % (0-100)",
    "partial_tp1_pct":          "Доля позиции, фиксируемая на TP1 (для статистики), % (0 = вся позиция до выхода)",
    "partial_tp2_pct":          "Доля позиции, фиксируемая на TP2 (для статистики), %",
    "max_ext_atr":              "Макс. отрыв цены от VWAP/EMA20, ATR (0 = выкл)",
    "max_candle_range_atr":     "Макс. размер сигнальной свечи, ATR (0 = выкл)",
    "max_daily_atr_progress":   "Макс. % дневного хода уже пройдено, % (0 = выкл)",
    "price_drift_max_atr":      "Макс. уход цены до отправки сигнала, ATR (0 = выкл)",
    "pullback_enabled":         "Ждать откат вместо входа в догонку (1/0)",
    "pullback_ttl_min":         "Сколько минут ждать откат",
    "shorts_regime_mode":       "Шорты: 0 всегда / 1 не против bull / 2 только при bear IMOEX",
    "intraday_only":            "Интрадей: закрывать всё в конце сессии (1/0)",
    "time_stop_candles":        "Тайм-стоп: свечей без прогресса (0 = выкл)",
    "time_stop_min_r":          "Тайм-стоп: мин. прогресс, R",
    "autotrade_max_positions":     "Автоторговля: макс. позиций одновременно",
    "autotrade_position_rub":      "Автоторговля: целевой размер позиции, ₽",
    "autotrade_position_max_rub":  "Автоторговля: макс. размер позиции, ₽",
    "autotrade_max_leverage":      "Автоторговля: потолок плеча (позиции/капитал; в песочнице всегда ≤ 2)",
    "autotrade_size_by_margin":    "Автоторговля: размер позиции от маржи (1) или фикс. сумма (0)",
    "autotrade_margin_use_pct":    "Автоторговля: доля покупательной способности в работу, %",
    "autotrade_live_margin":       "Автоторговля: в БОЕВОМ режиме размер от маржи (1/0)",
    "autotrade_margin_buffer_pct": "Автоторговля: запас свободной маржи, % капитала",
    "autotrade_max_risk_pct":      "Автоторговля: макс. риск сделки, % капитала",
    "autotrade_daily_loss_pct":    "Автоторговля: дневной лимит убытка, % (0.5–10)",
    "autotrade_min_score":         "Автоторговля: мин. tech_score входа",
    "autotrade_entry_slip_pct":    "Автоторговля: запас цены входа, %",
    "autotrade_flat_before_clearing": "Автоторговля: закрывать до клиринга 18:45 (1/0)",
    "fut_sl_min_risk_pct":        "Фьючерсы: мин. стоп, %",
    "fut_sl_max_risk_pct":        "Фьючерсы: макс. стоп, %",
    "autotrade_max_per_sector":   "Автоторговля: макс. позиций в секторе (0 = без лимита)",
    "autotrade_fee_pct":          "Автоторговля: комиссия за сторону, %",
    "autotrade_min_tp_cost_ratio": "Автоторговля: TP1 ≥ N× издержек (0 = выкл)",
    "autotrade_killswitch_n":      "Kill-switch: окно сделок (0 = выкл)",
    "autotrade_killswitch_min_avg_pct": "Kill-switch: мин. средний результат окна, %",
    "autotrade_dry_equity":        "Пробный режим: виртуальный капитал, ₽",
    "catalyst_required":           "Сигнал только при катализаторе (1/0)",
    "min_catalyst_score":          "Порог катализатора (0-100)",
    "priced_in_max_atr":           "Новость «в цене», если ушло более N ATR",
    "driver_mode":                 "Запрет сделки против драйвера (1/0)",
    "rvol_min":                    "Мин. RVOL (объём к норме для времени суток)",
    "min_atr_pct":                 "Мин. ATR 15m, % цены",
    "min_tp1_pct":                 "Мин. расстояние до TP1, %",
    "viab_range_mult":             "Запас хода дня к TP1, раз",
    "news_engine_v2":              "Новостной движок v2 (1/0, 0 = откат)",
    "news_llm_enabled":            "ИИ проверяет важные/спорные новости (1/0)",
    "news_llm_per_hour":           "Лимит ИИ-проверок новостей в час",
    "entry_not_before_min":        "Не входить раньше, мин от 00:00 (600 = 10:00, 0 = выкл)",
    "tp1_r_mult":                  "TP1 как доля стопа (0 = по уровням)",
    "tp2_r_mult":                  "TP2 как доля стопа (0 = авто)",
    "tp3_r_mult":                  "TP3 как доля стопа (0 = авто)",
    "daily_signal_cap":            "Лимит технических сигналов в день (0 = без лимита)",
    "signals_per_scan":            "Макс. сигналов за один скан (0 = до 5)",
    "pb_notify":                   "Сообщения теневого отката pb1 (1/0)",
}

_settings_cache: dict | None = None
_settings_cache_ts = 0.0

def get_bot_settings() -> dict[str, float]:
    """Возвращает текущие настройки - из Redis, с фоллбэком на дефолты."""
    global _settings_cache, _settings_cache_ts
    if _settings_cache is not None and time.time() - _settings_cache_ts < 30:     # v51: TTL 30 с (раньше - навсегда)
        return _settings_cache
    raw = _rget(RK_SETTINGS)
    if raw is None and _settings_cache is not None:      # v52: сбой/пустой ответ Redis - держим прежние настройки, а не дефолты
        _settings_cache_ts = time.time()
        return _settings_cache
    settings = dict(BOT_SETTINGS_DEFAULTS)
    if raw:
        try:
            saved = json.loads(raw)
            for k, v in saved.items():
                if k in BOT_SETTINGS_DEFAULTS:
                    settings[k] = v
        except Exception as e:
            logger.warning(f"get_bot_settings parse error: {e}")
    # v53 (однократно): снять жёсткое требование катализатора у уже сохранённых настроек. Дальше значение
    # меняется только вручную через /settings (флаг в Redis не даёт миграции повторяться).
    try:
        if _rget("moex:v53_catalyst_migrated") != "1":
            if float(settings.get("catalyst_required", 1) or 0) != 0:
                settings["catalyst_required"] = 0
                _rset(RK_SETTINGS, json.dumps(settings, ensure_ascii=False))
                logger.warning("v53: catalyst_required -> 0 (однократная миграция; вернуть можно в /settings)")
            _rset("moex:v53_catalyst_migrated", "1")
    except Exception as _mig_err:
        logger.debug(f"v53 migration: {_mig_err}")
    _settings_cache = settings
    _settings_cache_ts = time.time()
    return settings

BOT_SETTING_BOUNDS = {
    "autotrade_max_positions": (1, 10), "autotrade_position_rub": (300, 100000), "autotrade_position_max_rub": (300, 150000),
    "autotrade_max_leverage": (0.1, 12.0), "autotrade_size_by_margin": (0, 1), "autotrade_margin_use_pct": (10, 100), "autotrade_live_margin": (0, 1), "autotrade_margin_buffer_pct": (0, 50), "autotrade_max_risk_pct": (0.1, 3.0),
    "autotrade_daily_loss_pct": (0.5, 10.0), "autotrade_min_score": (50, 100), "autotrade_entry_slip_pct": (0, 1.0),
    "autotrade_flat_before_clearing": (0, 1), "autotrade_dry_equity": (1000, 10_000_000), "autotrade_fee_pct": (0, 0.5),
    "autotrade_min_tp_cost_ratio": (0, 20), "autotrade_killswitch_n": (0, 200), "autotrade_killswitch_min_avg_pct": (-2.0, 1.0),
    "fut_sl_min_risk_pct": (0.05, 3.0), "fut_sl_max_risk_pct": (0.2, 5.0),
    # v51: границы для сигнальных порогов (раньше можно было поставить 0/100 и незаметно выключить систему); 0 допустим там, где 0 = «выкл»
    "news_max_age_min": (5, 1440), "news_max_age_liquid_min": (1, 240), "min_tech_score_confirmed": (30, 100),
    "sl_min_risk_pct": (0.1, 5.0), "sl_max_risk_pct": (0.5, 10.0), "time_exit_loss_threshold": (-10.0, 0.0), "time_exit_tp1_progress": (0, 100),
    "pump_dump_vol_ratio": (1.0, 20.0), "news_dedup_similarity": (50, 100), "partial_tp1_pct": (0, 100), "partial_tp2_pct": (0, 100),
    "max_ext_atr": (0, 10), "max_candle_range_atr": (0, 10), "max_daily_atr_progress": (0, 300), "price_drift_max_atr": (0, 5),
    "pullback_enabled": (0, 1), "pullback_ttl_min": (0, 240), "shorts_regime_mode": (0, 2), "intraday_only": (0, 1),
    "time_stop_candles": (0, 50), "time_stop_min_r": (0, 3), "catalyst_required": (0, 1), "min_catalyst_score": (0, 100),
    "priced_in_max_atr": (0, 10), "driver_mode": (0, 1), "rvol_min": (0.5, 10.0), "min_atr_pct": (0, 3.0), "min_tp1_pct": (0, 5.0),
    "viab_range_mult": (0, 10), "news_engine_v2": (0, 1), "news_llm_enabled": (0, 1), "news_llm_per_hour": (0, 600),
    "entry_not_before_min": (0, 1439), "tp1_r_mult": (0, 10), "tp2_r_mult": (0, 20), "tp3_r_mult": (0, 30),
    "autotrade_max_per_sector": (0, 10),
    "daily_signal_cap": (0, 30), "signals_per_scan": (0, 10), "pb_notify": (0, 1),
}

def validate_bot_setting(key: str, value) -> str | None:
    """None = значение допустимо, иначе текст ошибки. Защита от опечаток и от «плечо 100 / лимит убытка выкл»."""
    try:
        v = float(value)
    except (TypeError, ValueError):
        return "нужно число"
    if not math.isfinite(v):
        return "нужно конечное число"
    b = BOT_SETTING_BOUNDS.get(key)
    if b and not (b[0] <= v <= b[1]):
        return f"допустимый диапазон: от {b[0]} до {b[1]}"
    return None

def _settings_allowed(chat_id, key: str | None = None) -> bool:
    """Менять настройки может только админ. Если ADMIN_CHAT_ID не задан - закрыто для сброса и всех autotrade_* (fail-closed)."""
    if ADMIN_CHAT_ID:
        return str(chat_id) == ADMIN_CHAT_ID
    return bool(key) and not key.startswith("autotrade_")

def set_bot_setting(key: str, value: float) -> bool:
    """Сохраняет одну настройку в Redis, сбрасывает кэш."""
    global _settings_cache
    if key not in BOT_SETTINGS_DEFAULTS:
        return False
    if validate_bot_setting(key, value) is not None:
        return False
    settings = get_bot_settings()
    settings[key] = value
    ok = _rset(RK_SETTINGS, json.dumps(settings, ensure_ascii=False))
    if ok:
        _settings_cache = settings
    return bool(ok)

def reset_bot_settings() -> bool:
    """Сбрасывает все настройки к дефолтным значениям."""
    global _settings_cache
    ok = _rset(RK_SETTINGS, json.dumps(BOT_SETTINGS_DEFAULTS, ensure_ascii=False))
    if ok:
        _settings_cache = dict(BOT_SETTINGS_DEFAULTS)
    return bool(ok)

_ai_enabled_cache: bool | None = None

def get_ai_enabled() -> bool:
    """Возвращает True если ИИ включен (по умолчанию True)."""
    global _ai_enabled_cache
    if _ai_enabled_cache is not None:
        return _ai_enabled_cache
    raw = _rget(RK_AI_ENABLED)
    if raw is not None:
        _ai_enabled_cache = raw.lower() in ("1", "true", "yes", "on")
    else:
        _ai_enabled_cache = True
    return _ai_enabled_cache

def set_ai_enabled(enabled: bool) -> bool:
    """Включает/выключает все ИИ-функции бота."""
    global _ai_enabled_cache
    ok = _rset(RK_AI_ENABLED, "1" if enabled else "0")
    _ai_enabled_cache = enabled
    return ok

RK_WEEKEND_BRIEFING_ENABLED = "moex:weekend_briefing_enabled"
_weekend_briefing_enabled_cache: bool | None = None

def get_weekend_briefing_enabled() -> bool:
    """Брифинг выходного дня включён? По умолчанию True (прежнее поведение)."""
    global _weekend_briefing_enabled_cache
    if _weekend_briefing_enabled_cache is not None:
        return _weekend_briefing_enabled_cache
    raw = _rget(RK_WEEKEND_BRIEFING_ENABLED)
    _weekend_briefing_enabled_cache = (raw.lower() in ("1", "true", "yes", "on")) if raw is not None else True
    return _weekend_briefing_enabled_cache

def set_weekend_briefing_enabled(enabled: bool) -> bool:
    global _weekend_briefing_enabled_cache
    ok = _rset(RK_WEEKEND_BRIEFING_ENABLED, "1" if enabled else "0")
    _weekend_briefing_enabled_cache = enabled
    return ok

RK_FUTURES_SCAN_ENABLED = "moex:futures_scan_enabled"
_futures_scan_enabled_cache: bool | None = None

RK_GLOBAL_SCAN_MODE = "moex:global_scan_mode"
_global_scan_mode_cache: str | None = None

def get_scan_mode() -> str:
    """Режим (low/mid/hard) для АВТОМАТИЧЕСКОГО сканера (run_scanner_broadcast,
    run_futures_broadcast). Раньше эти функции были жёстко прописаны на
    TRADE_MODES['mid'] независимо от того, что выбрано в /mode - то есть
    выбор HARD никак не влиял на реальный поток сигналов автоскана, только
    на ручной /analyze. По умолчанию 'mid' (поведение не меняется, пока
    явно не переключишь)."""
    global _global_scan_mode_cache
    if _global_scan_mode_cache is not None:
        return _global_scan_mode_cache
    raw = _rget(RK_GLOBAL_SCAN_MODE)
    _global_scan_mode_cache = raw if raw in TRADE_MODES else "mid"
    return _global_scan_mode_cache

def set_scan_mode(mode: str) -> bool:
    global _global_scan_mode_cache
    if mode not in TRADE_MODES:
        return False
    ok = _rset(RK_GLOBAL_SCAN_MODE, mode)
    _global_scan_mode_cache = mode
    return ok

def get_futures_scan_enabled() -> bool:
    """Возвращает True если автоскан фьючерсов включен (по умолчанию True)."""
    global _futures_scan_enabled_cache
    if _futures_scan_enabled_cache is not None:
        return _futures_scan_enabled_cache
    raw = _rget(RK_FUTURES_SCAN_ENABLED)
    if raw is not None:
        _futures_scan_enabled_cache = raw.lower() in ("1", "true", "yes", "on")
    else:
        _futures_scan_enabled_cache = True
    return _futures_scan_enabled_cache

def set_futures_scan_enabled(enabled: bool) -> bool:
    """Включает/выключает автоскан фьючерсов (broadcast сигналов), не трогая
    сам вотчлист фьючерсов - удобно временно заглушить спам без удаления
    списка контрактов."""
    global _futures_scan_enabled_cache
    ok = _rset(RK_FUTURES_SCAN_ENABLED, "1" if enabled else "0")
    _futures_scan_enabled_cache = enabled
    return ok


from telegram.ext import PersistenceInput

class RedisChatDataPersistence(BasePersistence):
    """
    Минимальный BasePersistence который хранит только chat_data в Redis.
    bot_data и user_data не используются - не сохраняем.

    Хранение: Redis HASH под ключом RK_CHAT_DATA, где поле - chat_id,
    значение - JSON конкретного чата. Раньше был один JSON-блоб всех чатов
    сразу (_load читал и переписывал ВЕСЬ объект на каждое обновление любого
    чата) - O(N) операций на каждое сообщение при N активных чатах. HSET/
    HGET по конкретному полю - O(1) относительно числа чатов.
    """

    def __init__(self):
        super().__init__(
            store_data=PersistenceInput(
                bot_data=False,
                chat_data=True,
                user_data=False,
                callback_data=False,
            )
        )

    def _load_one(self, chat_id) -> dict:
        r = _get_redis()
        if not r:
            return {}
        try:
            raw = r.hget(RK_CHAT_DATA, str(chat_id))
            if raw:
                return json.loads(raw)
        except Exception as e:
            logger.warning(f"RedisPersistence hget error ({chat_id}): {e}")
        return {}

    def _load_all(self) -> dict:
        """Используется только для get_chat_data() - единоразовая загрузка
        всех чатов при старте приложения, не на каждое сообщение."""
        r = _get_redis()
        if not r:
            return {}
        try:
            raw_map = r.hgetall(RK_CHAT_DATA)
            result = {}
            for chat_id_str, raw in raw_map.items():
                try:
                    result[chat_id_str] = json.loads(raw)
                except Exception:
                    continue
            return result
        except Exception as e:
            logger.warning(f"RedisPersistence hgetall error: {e}")
            return {}

    def _save_one(self, chat_id, data: dict) -> None:
        r = _get_redis()
        if not r:
            return
        try:
            r.hset(RK_CHAT_DATA, str(chat_id), json.dumps(data, ensure_ascii=False))
        except Exception as e:
            logger.warning(f"RedisPersistence hset error ({chat_id}): {e}")

    def _delete_one(self, chat_id) -> None:
        r = _get_redis()
        if not r:
            return
        try:
            r.hdel(RK_CHAT_DATA, str(chat_id))
        except Exception as e:
            logger.warning(f"RedisPersistence hdel error ({chat_id}): {e}")

    async def get_chat_data(self) -> dict:
        return self._load_all()

    async def update_chat_data(self, chat_id: int, data: object) -> None:
        self._save_one(chat_id, data)

    async def drop_chat_data(self, chat_id: int) -> None:
        self._delete_one(chat_id)

    async def get_bot_data(self) -> dict:
        return {}

    async def update_bot_data(self, data: object) -> None:
        pass

    async def get_user_data(self) -> dict:
        return {}

    async def update_user_data(self, user_id: int, data: object) -> None:
        pass

    async def drop_user_data(self, user_id: int) -> None:
        pass

    async def get_callback_data(self):
        return None

    async def update_callback_data(self, data: object) -> None:
        pass

    async def flush(self) -> None:
        pass  

    async def refresh_bot_data(self, bot_data: dict) -> None:
        pass  

    async def refresh_chat_data(self, chat_id: int, chat_data: dict) -> None:
        
        saved = self._load_one(chat_id)
        if saved:
            chat_data.update(saved)

    async def refresh_user_data(self, user_id: int, user_data: dict) -> None:
        pass  

    async def get_conversations(self, name: str):
        return {}

    async def update_conversation(self, name: str, key: tuple, new_state: object) -> None:
        pass  
RK_SCANNER_CHATS = "moex:scanner_chats"
RK_SIGNAL_LOG    = "moex:signal_log"
RK_AI_ENABLED   = "moex:ai_enabled"

TRADES_FILE            = Path("open_trades.json")
SCANNER_FILE           = Path("scanner_state.json")
WATCHLIST_FILE         = Path("watchlist.json")
FIGI_FILE              = Path("figi_result.json")
FUTURES_WATCHLIST_FILE = Path("futures_watchlist.json")
FUTURES_EXPIRY_FILE    = Path("futures_expiry.json")
CALENDAR_FILE          = Path("calendar_events.json")

ADV_MIN_CANDLES = 20   

LIQUID_TICKERS = {
    "SBER", "SBERP", "GAZP", "LKOH", "ROSN", "NVTK", "TATN", "GMKN",
    "CHMF", "NLMK", "YDEX", "MGNT", "X5", "VTBR", "MOEX", "TCSG",
    "AFLT", "POSI", "MAGN", "OZON", "SNGS",
}

def get_liquidity_tier(ticker: str, df: pd.DataFrame) -> tuple[str, str]:
    """
    Возвращает (tier, warning).
    tier: 'high' | 'medium' | 'low'
    warning: строка предупреждения или ''
    """
    if ticker in LIQUID_TICKERS:
        return "high", ""
    if "volume" not in df.columns or len(df) < ADV_MIN_CANDLES:
        return "medium", ""

    recent = df.tail(ADV_MIN_CANDLES)
    avg_vol = float(recent["volume"].mean())
    price   = float(df["close"].iloc[-1])
    
    avg_rub = avg_vol * price

    if avg_rub >= 50_000_000:    
        return "high", ""
    elif avg_rub >= 5_000_000:   
        return "medium", f"⚠️ Средняя ликвидность (~{avg_rub/1e6:.0f} млн руб/свеча)"
    else:                         
        return "low", f"🔴 Низкая ликвидность (~{avg_rub/1e6:.1f} млн руб/свеча) - спред может быть высоким"

def news_display_text(item: dict, maxlen: int = 140) -> str:
    """
    Текст новости для показа человеку. У некоторых Telegram-каналов (через
    RSSHub) в <title> лежат только хэштеги/флаги без содержательного текста
    (например "❗🇷🇺#YDEX #spo") - реальное описание, если оно есть, лежит
    в <description>. Раньше description использовался только для
    сопоставления ключевых слов при классификации, а в сообщениях
    пользователю всегда показывался голый title - отсюда "непонятно, про
    какую новость вообще пишет бот".
    """
    title = (item.get("title") or "").strip()
    desc  = re.sub(r'<[^>]+>', ' ', item.get("desc") or "")
    desc  = re.sub(r'\s+', ' ', desc).strip()

    # Заголовок без хэштегов/упоминаний/эмодзи-символов - если после этого
    # осталось меньше ~15 значимых символов, значит там не было предложения.
    stripped = re.sub(r'[#@][\wа-яА-ЯёЁ]+', '', title)
    stripped = re.sub(r'[^\w\sа-яА-ЯёЁ]', '', stripped)
    stripped = re.sub(r'\s+', ' ', stripped).strip()

    if len(stripped) >= 15:
        text = title
    elif desc and desc.lower() != title.lower():
        text = f"{title} — {desc}" if title else desc
    else:
        text = title or "(источник не дал текста новости, только теги)"

    dur = item.get("duration_label", "")
    return (dur + text)[:maxlen]

def fmt_price_cb(x) -> str:
    """
    Формат цены для callback_data кнопок (без разделителя тысяч - иначе
    float() не распарсит обратно при нажатии, там просто data.split("_")
    + float()). Раньше здесь был жёсткий .2f - для копеечных акций (ТГК-1
    и т.д.) любая цена ниже 0.01 округлялась в "0.00", и при нажатии кнопки
    открывалась бы сделка с entry=0 - деление на ноль при расчёте риска/PnL.
    """
    try:
        x = float(x)
    except (TypeError, ValueError):
        return "0"
    ax = abs(x)
    if ax == 0 or ax >= 1:
        return f"{x:.2f}"
    elif ax >= 0.01:
        return f"{x:.4f}"
    else:
        return f"{x:.6f}"

def fmt_price(x) -> str:
    """
    Форматирует цену для сообщений. Обычные бумаги - как раньше, 2 знака
    после запятой с разделителем тысяч (1,294.80). Но акции вроде ТГК-1
    (TGKA), ОГК-2 (OGKB), Мосэнерго (MSNG) торгуются по доле копейки
    (например 0.0051 ₽) - при жёстких 2 знаках такая цена ВСЕГДА
    показывалась как "0.00" абсолютно везде (вход, SL, TP, закрытие
    сделки) - выглядело как полностью сломанные данные, хотя внутренний
    расчёт (PnL и т.д.) был верным - терялось только отображение.
    """
    try:
        x = float(x)
    except (TypeError, ValueError):
        return str(x)
    ax = abs(x)
    if ax == 0 or ax >= 1:
        return f"{x:,.2f}"
    elif ax >= 0.01:
        return f"{x:,.4f}"
    else:
        return f"{x:,.6f}"

def esc(text: str) -> str:
    """Экранирует спецсимволы HTML для Telegram parse_mode=HTML."""
    return (str(text)
            .replace("&", "&amp;")
            .replace("<", "&lt;")
            .replace(">", "&gt;"))

def load_trades() -> dict:
    try:
        return _load_json(RK_TRADES, TRADES_FILE, {})
    except Exception:
        return {}

def save_trades(d: dict):
    _save_json(RK_TRADES, TRADES_FILE, d)

def open_trade(ticker: str, direction: str, entry: float,
               sl: float, tp1: float, tp2: float, tp3: float,
               chat_id: int, tf: str = "15m",
               tech_score: int = 0, filter_status: str = "",
               anomaly: str = "", ai_summary: str = "") -> str:
    """Открывает сделку, сохраняя метаданные для подробного журнала."""
    if not entry or entry <= 0:
        logger.error(f"open_trade: некорректная цена входа entry={entry} для {ticker}, сделка не открыта")
        raise ValueError(f"Некорректная цена входа: {entry}")

    trades = load_trades()
    base_id = f"{ticker}_{int(time.time())}"
    trade_id = base_id
    _n = 2
    while trade_id in trades:  # две сделки по тикеру в одну секунду не должны затирать друг друга
        trade_id = f"{base_id}_{_n}"
        _n += 1
    max_hold_min = TIME_EXIT_MAP.get(tf.lower(), TIME_EXIT_MAP["15m"])
    trades[trade_id] = {
        "ticker":               ticker,
        "direction":            direction.upper(),
        "entry":                entry,
        "sl":                   sl,
        "sl_original":          sl,
        "tp1":                  tp1,
        "tp2":                  tp2,
        "tp3":                  tp3,
        "status":               "open",
        "chat_id":              chat_id,
        "opened_at":            datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S"),
        "tf":                   tf,
        "sl_moved_to_be":       False,
        "sl_moved_to_tp1":      False,
        "high_price":           entry,
        "low_price":            entry,
        "max_holding_minutes":  max_hold_min,
        
        "tech_score":           tech_score,
        "filter_status":        filter_status,
        "anomaly":              anomaly,
        "ai_summary":           ai_summary,
    }
    save_trades(trades)
    return trade_id

def close_trade(trade_id: str, reason: str, price: float) -> dict | None:
    trades = load_trades()
    if trade_id not in trades:
        return None
    t = trades[trade_id]
    t["status"] = "closed"
    t["close_reason"] = reason
    t["close_price"] = price
    t["closed_at"] = datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%S")

    entry = t.get("entry", 0)
    if entry:
        if t["direction"] == "LONG":
            pnl_pct = (price - entry) / entry * 100
        else:
            pnl_pct = (entry - price) / entry * 100
    else:
        logger.warning(f"close_trade {trade_id}: entry=0, PnL не рассчитан")
        pnl_pct = 0.0
    t["pnl_pct"] = round(pnl_pct, 2)

    save_trades(trades)
    return t

# === 📐 Учёт результата сделки с частичными фиксациями ==========================================
# Раньше итог = (цена закрытия - вход) по ВСЕЙ позиции. Сделка, где TP1 взят, стоп перенесён в
# безубыток и остаток закрыт в ноль (VTBR: TP1 56.00, выход 55.17, вход 55.18), записывалась как
# убыток -0.02% и "SL", хотя TP1 уже принёс +1.49% на зафиксированную часть. Отсюда занижённые
# винрейт и средний P&L во всей статистике. Теперь: доля partial_tp1_pct закрывается на TP1,
# partial_tp2_pct - на TP2, остаток - по цене выхода (как и сказано в советах "фиксируй часть").
CLOSE_REASON_LABELS = {
    "SL": "🛑 SL", "SL_BE": "🛡 безубыток (TP1 взят)", "SL_TP1": "🔒 стоп на TP1 (TP2 взят)",
    "TP3": "🎯 TP3", "TP2": "🎯 TP2", "TP1": "🎯 TP1", "manual": "🔒 ручное",
    "EOD": "🕐 конец сессии", "Time Exit": "🕐 тайм-аут", "TIMEOUT": "🕐 тайм-аут",
}

def close_reason_label(reason: str) -> str:
    return CLOSE_REASON_LABELS.get(reason, reason or "-")

def _scale_out_fractions() -> tuple[float, float]:
    """(доля на TP1, доля на TP2) из настроек, 0..1; сумма не больше 1."""
    try:
        st = get_bot_settings()
        f1 = float(st.get("partial_tp1_pct", 50))
        f2 = float(st.get("partial_tp2_pct", 25))
    except Exception:
        f1, f2 = 50.0, 25.0
    f1 = max(0.0, min(100.0, f1)) / 100
    f2 = max(0.0, min(100.0, f2)) / 100
    if f1 + f2 > 1:
        f2 = max(0.0, 1 - f1)
    return f1, f2

def _trade_pct(t: dict, price: float) -> float:
    """Результат по цене в % от входа с учётом направления."""
    entry = t.get("entry") or 0
    if not entry:
        return 0.0
    return ((price - entry) / entry * 100) if t.get("direction") == "LONG" else ((entry - price) / entry * 100)

def trade_reached_tp(t: dict) -> tuple[bool, bool]:
    """(TP1 был достигнут, TP2 был достигнут) - по флагам сделки и причине закрытия.
    Закрытие по TP3 означает, что цена прошла и TP1, и TP2, даже если монитор их не успел отметить."""
    reason = t.get("close_reason")
    r2 = bool(t.get("sl_moved_to_tp1")) or t.get("status") == "tp2_hit" or reason in ("TP2", "TP3")
    r1 = bool(t.get("sl_moved_to_be")) or r2 or t.get("status") == "tp1_hit" or reason == "TP1"
    return r1, r2

def trade_pnl_raw(t: dict) -> float:
    """Старый способ: вся позиция по цене закрытия."""
    if t.get("entry") and t.get("close_price"):
        return _trade_pct(t, t["close_price"])
    return float(t.get("pnl_pct") or 0)

def trade_pnl(t: dict) -> float:
    """Итог закрытой сделки с частичными фиксациями на TP1/TP2 (см. настройки partial_tp1_pct/partial_tp2_pct)."""
    if not (t.get("entry") and t.get("close_price")):
        return float(t.get("pnl_pct") or 0)
    r1, r2 = trade_reached_tp(t)
    if not r1 or not t.get("tp1"):
        return _trade_pct(t, t["close_price"])
    f1, f2 = _scale_out_fractions()
    if not r2 or not t.get("tp2"):
        f2 = 0.0
    rest = 1 - f1 - f2
    return f1 * _trade_pct(t, t["tp1"]) + f2 * _trade_pct(t, t["tp2"]) + rest * _trade_pct(t, t["close_price"])

def trade_close_reason(t: dict) -> str:
    """Причина закрытия для людей: 'SL' после взятого TP1 - это безубыток, а не проигрыш
    (работает и для старых записей, где всё сохранялось как 'SL')."""
    r = t.get("close_reason", "")
    if r == "SL":
        if t.get("sl_moved_to_tp1"):
            return "SL_TP1"
        if t.get("sl_moved_to_be"):
            return "SL_BE"
    return r

# === 🔐 Атомарные async-обёртки над open_trade/close_trade ===
# open_trade/close_trade сами по себе синхронные (без await внутри), поэтому
# в текущем однопроцессном asyncio-приложении их read-modify-write уже
# выполняется без переключения на другие корутины. Обёртки через
# _TRADE_STORE_LOCK — это защита на будущее (если load/save когда-нибудь
# станут асинхронными, например при переходе на async-redis) и явная
# сериализация конкурентных вызовов из разных команд/фоновых циклов.
async def open_trade_safe(*args, **kwargs) -> str:
    async with _TRADE_STORE_LOCK:
        return open_trade(*args, **kwargs)

async def close_trade_safe(*args, **kwargs) -> dict | None:
    async with _TRADE_STORE_LOCK:
        return close_trade(*args, **kwargs)

async def _update_trade_safe(trade_id: str, **fields) -> None:
    """Точечно обновляет поля одной сделки на СВЕЖЕЙ копии хранилища.
    Монитор держит кэш trades между await'ами (опрос цен), и запись всего кэша
    целиком затирала сделки, открытые/закрытые за это время (потеря pnl_pct,
    close_price, новой сделки и т.д.). Закрытую сделку не трогаем."""
    async with _TRADE_STORE_LOCK:
        trades = load_trades()
        tr = trades.get(trade_id)
        if tr is None or tr.get("status") == "closed":
            return
        tr.update(fields)
        save_trades(trades)

def format_trade_status(t: dict) -> str:
    """Форматирует текущий статус сделки для Telegram."""
    direction_e = "🟩 LONG" if t["direction"] == "LONG" else "🟥 SHORT"
    status_map = {
        "open":      "🔵 Открыта",
        "tp1_hit":   "🟡 TP1 достигнут",
        "tp2_hit":   "🟠 TP2 достигнут",
        "closed":    "⚫ Закрыта",
    }
    status = status_map.get(t["status"], t["status"])
    sl_note = ""
    if t.get("sl_moved_to_tp1"):
        sl_note = " (SL на TP1)"
    elif t.get("sl_moved_to_be"):
        sl_note = " (SL в б/у)"

    lines = [
        f"<b>{t['ticker']}</b> {direction_e} | {status}",
        f"Вход: {fmt_price(t['entry'])} ₽  |  TF: {t['tf']}",
        f"SL: {fmt_price(t['sl'])} ₽{sl_note}",
        f"TP1: {fmt_price(t['tp1'])} ₽  TP2: {fmt_price(t['tp2'])} ₽  TP3: {fmt_price(t['tp3'])} ₽",
        f"Открыта: {t['opened_at'][:16].replace('T', ' ')}",
    ]
    if t.get("close_price"):
        pnl = trade_pnl(t)
        pnl_e = "📈" if pnl >= 0 else "📉"
        lines.append(f"Закрыта по {fmt_price(t['close_price'])} ₽  {pnl_e} {pnl:+.2f}%")
    return "\n".join(lines)

async def _get_momentum_exit_advice(ticker: str, figi: str, is_long: bool) -> str:
    """
    УМНЫЙ СОВЕТНИК: Анализирует свечи и объём в момент TP1/TP2 и даёт совет:
    держать дальше или закрывать памп/позицию прямо сейчас.
    """
    try:
        df = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_5_MIN", 30)
        if df is None or len(df) < 15:
            return "📌 <i>Перенеси SL в безубыток и контролируй позицию.</i>"

        df = calculate_indicators(df, tf="5m")
        last = df.iloc[-1]

        vol_r  = _safe_vol_ratio(last.get("vol_ratio"), 1.0)
        rsi    = float(last.get("rsi", 50) or 50)
        candle = detect_candle_pattern(df)

        warnings = []
        is_strong = True

        if is_long:
            if vol_r < 0.8:
                warnings.append(f"Объём упал (x{vol_r:.1f} - импульс тухнет)")
                is_strong = False
            if rsi > 75:
                warnings.append(f"RSI перекуплен ({rsi:.0f}) - риск отката")
                is_strong = False
            if "сверху" in candle or "Медвежье" in candle:
                warnings.append(f"{candle} - сигнал разворота")
                is_strong = False
        else:
            if vol_r < 0.8:
                warnings.append(f"Объём упал (x{vol_r:.1f} - импульс тухнет)")
                is_strong = False
            if rsi < 25:
                warnings.append(f"RSI перепродан ({rsi:.0f}) - риск отскока")
                is_strong = False
            if "снизу" in candle or "Бычье" in candle:
                warnings.append(f"{candle} - сигнал разворота")
                is_strong = False

        if not is_strong and warnings:
            return (
                f"⚠️ <b>СОВЕТ: Закрывай позицию или фиксируй 70%!</b>\n"
                f"<i>Причины: {', '.join(warnings)}</i>"
            )
        else:
            return (
                f"🚀 <b>СОВЕТ: Импульс сильный, ДЕРЖИ ДАЛЬШЕ!</b>\n"
                f"<i>Объём x{vol_r:.1f}, RSI {rsi:.0f}. Держим до TP2/TP3.</i>"
            )
    except Exception as e:
        logger.debug(f"momentum_exit_advice error {ticker}: {e}")
        return "📌 <i>Перенеси SL в безубыток и контролируй позицию.</i>"

TIME_EXIT_MIN_HOURS = 3  # минимальная "выдержка" сделки перед тем, как таймаут-выход может сработать

async def _check_trade(trade_id: str, t: dict, price: float, trades_cache: dict = None) -> str | None:
    trades = trades_cache if trades_cache is not None else load_trades()
    if trade_id not in trades:
        return None

    if t.get("status") == "closed":
        return None

    ticker    = t["ticker"]
    direction = t["direction"]
    entry     = t["entry"]
    sl        = t["sl"]
    tp1       = t["tp1"]
    tp2       = t["tp2"]
    tp3       = t["tp3"]
    status    = t["status"]
    is_long   = direction == "LONG"

    figi = MOEX_STOCKS.get(ticker, ("",))[0] or FUTURES.get(ticker, ("",))[0]

    # 1. СРАБАТЫВАНИЕ СТОП-ЛОССА (SL)
    sl_hit = (is_long and price <= sl) or (not is_long and price >= sl)
    if sl_hit:
        t["status"] = "closed"
        trades[trade_id]["status"] = "closed"
        sl_reason = "SL_TP1" if t.get("sl_moved_to_tp1") else ("SL_BE" if t.get("sl_moved_to_be") else "SL")
        closed = await close_trade_safe(trade_id, sl_reason, price)
        if closed:
            t.update(closed)
            trades[trade_id].update(closed)
        pnl = trade_pnl(closed) if closed else 0
        pnl_e = "📈" if pnl >= 0 else "📉"
        sl_type = "безубыток" if t.get("sl_moved_to_be") and not t.get("sl_moved_to_tp1") else ("TP1" if t.get("sl_moved_to_tp1") else "стоп")
        if sl_reason == "SL" or not closed:
            return (
                f"🛑 <b>SL сработал - {ticker} {direction}</b>\n"
                f"Цена: {fmt_price(price)} ₽ | SL ({sl_type}): {fmt_price(sl)} ₽\n"
                f"{pnl_e} Результат: {pnl:+.2f}%\n"
                f"<i>Сделка закрыта.</i>"
            )
        # стоп сработал ПОСЛЕ взятого TP1/TP2: часть прибыли уже зафиксирована - это не проигрыш
        f1, f2 = _scale_out_fractions()
        _r1, _r2 = trade_reached_tp(closed)
        parts = [
            f"🛡 <b>Защитный стоп - {ticker} {direction}</b>",
            f"Цена: {fmt_price(price)} ₽ | SL ({sl_type}): {fmt_price(sl)} ₽",
        ]
        if f1 > 0:
            parts.append(f"💰 TP1 взят: {f1 * 100:.0f}% позиции по {fmt_price(tp1)} ₽ ({_trade_pct(closed, tp1):+.2f}%)")
        if _r2 and f2 > 0:
            parts.append(f"💰 TP2 взят: {f2 * 100:.0f}% позиции по {fmt_price(tp2)} ₽ ({_trade_pct(closed, tp2):+.2f}%)")
        parts += [
            f"↩️ Остаток закрыт по цене выхода: {trade_pnl_raw(closed):+.2f}%",
            f"{pnl_e} <b>Итог сделки: {pnl:+.2f}%</b>",
            "<i>Сделка закрыта.</i>",
        ]
        return "\n".join(parts)

    # 2. ТЕЙК 3 (TP3) - ПОЛНОЕ ЗАКРЫТИЕ
    tp3_hit = (is_long and price >= tp3) or (not is_long and price <= tp3)
    if tp3_hit and status in ("open", "tp1_hit", "tp2_hit"):
        t["status"] = "closed"
        trades[trade_id]["status"] = "closed"
        closed = await close_trade_safe(trade_id, "TP3", price)
        if closed:
            t.update(closed)
            trades[trade_id].update(closed)
        pnl = trade_pnl(closed) if closed else 0
        _f1, _f2 = _scale_out_fractions()
        _note = (f"\n<i>С учётом частичных фиксаций: {_f1 * 100:.0f}% на TP1, {_f2 * 100:.0f}% на TP2</i>"
                 if (_f1 > 0 or _f2 > 0) else "")
        return (
            f"🎯🎯🎯 <b>TP3 достигнут - {ticker}!</b>\n"
            f"Цена: {fmt_price(price)} ₽ | TP3: {fmt_price(tp3)} ₽\n"
            f"📈 Результат: {pnl:+.2f}%{_note}\n"
            f"<b>Отличная сделка, позиция полностью закрыта!</b>"
        )

    # 3. ТЕЙК 2 (TP2) - СТОП ПЕРЕНОСИТСЯ НА TP1
    tp2_hit = (is_long and price >= tp2) or (not is_long and price <= tp2)
    if tp2_hit and status == "tp1_hit":
        trades[trade_id]["status"] = "tp2_hit"
        t["status"] = "tp2_hit"
        _fields = {"status": "tp2_hit"}
        if not t.get("sl_moved_to_tp1"):
            trades[trade_id]["sl"] = tp1
            t["sl"] = tp1 # ИСПРАВЛЕНИЕ: Мгновенно обновляем стоп в памяти!
            trades[trade_id]["sl_moved_to_tp1"] = True
            t["sl_moved_to_tp1"] = True
            _fields.update(sl=tp1, sl_moved_to_tp1=True)
        await _update_trade_safe(trade_id, **_fields)
        
        advice = await _get_momentum_exit_advice(ticker, figi, is_long)
        return (
            f"🎯🎯 <b>TP2 достигнут - {ticker}!</b>\n"
            f"Цена: {fmt_price(price)} ₽ | TP2: {fmt_price(tp2)} ₽\n"
            f"📌 SL перенесён на уровень TP1 ({fmt_price(tp1)} ₽)\n\n"
            f"{advice}"
        )

    # 4. ТЕЙК 1 (TP1) - СТОП ПЕРЕНОСИТСЯ В БЕЗУБЫТОК (ТОЧКА ВХОДА)
    tp1_hit = (is_long and price >= tp1) or (not is_long and price <= tp1)
    if tp1_hit and status == "open":
        trades[trade_id]["status"] = "tp1_hit"
        t["status"] = "tp1_hit"
        _fields = {"status": "tp1_hit"}
        if not t.get("sl_moved_to_be"):
            trades[trade_id]["sl"] = entry
            t["sl"] = entry # ИСПРАВЛЕНИЕ: Мгновенно обновляем стоп в памяти!
            trades[trade_id]["sl_moved_to_be"] = True
            t["sl_moved_to_be"] = True
            _fields.update(sl=entry, sl_moved_to_be=True)
        await _update_trade_safe(trade_id, **_fields)

        advice = await _get_momentum_exit_advice(ticker, figi, is_long)
        _f1, _ = _scale_out_fractions()
        _fix = (f"💰 Фиксация {_f1 * 100:.0f}% на TP1: {_f1 * _trade_pct(t, tp1):+.2f}% к позиции (учтено в статистике)\n"
                if _f1 > 0 else "")
        return (
            f"🎯 <b>TP1 достигнут - {ticker}!</b>\n"
            f"Цена: {fmt_price(price)} ₽ | TP1: {fmt_price(tp1)} ₽\n"
            f"📌 SL перенесён в БЕЗУБЫТОК ({fmt_price(entry)} ₽)\n"
            f"{_fix}\n"
            f"{advice}"
        )

    # 5. ТАЙМАУТ-ВЫХОД: сделка давно открыта, в минусе и без прогресса к TP1.
    # Раньше настройки time_exit_loss_threshold/time_exit_tp1_progress были
    # в /settings, но сама фича не была написана вообще - ничего не
    # проверяло ни возраст сделки, ни прогресс. Идея: если рынок за
    # TIME_EXIT_MIN_HOURS не подтвердил сетап (цена так и не продвинулась к
    # TP1), а результат хуже порога убытка - выходим сами, не дожидаясь SL,
    # чтобы не сидеть в застрявшей позиции "на надежде".
    if status == "open":
        try:
            opened_dt = datetime.strptime(t.get("opened_at", ""), "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc)
            elapsed_hours = (datetime.now(timezone.utc) - opened_dt).total_seconds() / 3600
        except Exception:
            elapsed_hours = 0

        # Порог выдержки берём из сделки (TIME_EXIT_MAP по её таймфрейму, поле
        # max_holding_minutes); для старых сделок без поля - общий TIME_EXIT_MIN_HOURS.
        try:
            _hold_hours = float(t.get("max_holding_minutes")) / 60
            if _hold_hours <= 0:
                raise ValueError
        except (TypeError, ValueError):
            _hold_hours = TIME_EXIT_MIN_HOURS

        # v35: ТАЙМ-СТОП. Старое правило ниже закрывало только при -1.5% и прогрессе <30% к TP1,
        # поэтому «застрявшая» позиция висела до конца сессии, а потом переносилась на завтра.
        # Теперь: N свечей без прогресса в R -> выход (если TP1 так и не взят).
        _ts_c = int(get_bot_settings().get("time_stop_candles", 5) or 0)
        if _ts_c > 0:
            _risk = abs(entry - float(t.get("sl_original", sl) or sl))
            _tfm = TF_MAP.get(str(t.get("tf", "15m")).lower(), TF_MAP["15m"])[1]
            if _risk > 0 and elapsed_hours * 60 >= _ts_c * _tfm:
                _prog_r = ((price - entry) if is_long else (entry - price)) / _risk
                _min_r = float(get_bot_settings().get("time_stop_min_r", 0.3) or 0)
                if _prog_r < _min_r:
                    t["status"] = "closed"
                    trades[trade_id]["status"] = "closed"
                    closed = await close_trade_safe(trade_id, "TIMEOUT", price)
                    if closed:
                        t.update(closed)
                        trades[trade_id].update(closed)
                    _pnl = trade_pnl(closed) if closed else (((price - entry) / entry * 100) if is_long else ((entry - price) / entry * 100))
                    return (
                        f"⏱ <b>Тайм-стоп - {ticker} {direction}</b>\n"
                        f"Цена: {fmt_price(price)} ₽ | В сделке: {elapsed_hours * 60:.0f} мин ({_ts_c} свечей)\n"
                        f"Прогресс {_prog_r:+.2f}R (нужно ≥ {_min_r:.2f}R) | Результат: {_pnl:+.2f}%\n"
                        f"<i>Движения нет - выходим, не ждём стопа и не переносим на завтра.</i>"
                    )

        if elapsed_hours >= _hold_hours:
            pnl_pct = ((price - entry) / entry * 100) if is_long else ((entry - price) / entry * 100)
            tp1_distance = abs(tp1 - entry)
            if tp1_distance > 0:
                progress_pct = (((price - entry) / tp1_distance * 100) if is_long
                                else ((entry - price) / tp1_distance * 100))
            else:
                progress_pct = 0

            _settings      = get_bot_settings()
            loss_threshold = _settings["time_exit_loss_threshold"]
            min_progress   = _settings["time_exit_tp1_progress"]

            if pnl_pct <= loss_threshold and progress_pct < min_progress:
                t["status"] = "closed"
                trades[trade_id]["status"] = "closed"
                closed = await close_trade_safe(trade_id, "TIMEOUT", price)
                if closed:
                    t.update(closed)
                    trades[trade_id].update(closed)
                pnl = trade_pnl(closed) if closed else pnl_pct
                return (
                    f"⏱ <b>Закрыто по таймауту - {ticker} {direction}</b>\n"
                    f"Цена: {fmt_price(price)} ₽ | В сделке: {elapsed_hours:.1f}ч\n"
                    f"📉 Результат: {pnl:+.2f}% (прогресс к TP1: {progress_pct:.0f}%)\n"
                    f"<i>Идея не подтвердилась за отведённое время - вышли сами, не дожидаясь SL.</i>"
                )

    return None
             

async def _force_close_all(app, fetch_price_fn, moex_stocks):
    """EOD закрытие сессии.
    Логика:
    - Фьючерсы: закрываем всегда (нет переноса)
    - Акции в минусе (pnl < 0) и SL не перенесён в б/у: закрываем
    - Акции в плюсе или SL в б/у: оставляем, уведомляем о переносе
    """
    trades = load_trades()
    open_trades = {k: v for k, v in trades.items() if v["status"] in ("open", "tp1_hit", "tp2_hit")}
    if not open_trades:
        return

    for trade_id, t in open_trades.items():
        ticker    = t["ticker"]
        direction = t["direction"]
        entry     = t["entry"]
        is_long   = direction == "LONG"
        is_future = ticker in FUTURES

        if ticker in moex_stocks:
            figi = moex_stocks[ticker][0]
        elif ticker in FUTURES:
            figi = FUTURES[ticker][0]
        else:
            figi = ""

        price = await fetch_price_fn(figi) if figi else None
        if not price:
            price = entry

        pnl_pct = (price - entry) / entry * 100 if is_long else (entry - price) / entry * 100
        pnl_e   = "📈" if pnl_pct >= 0 else "📉"
        sl_in_be = t.get("sl_moved_to_be") or t.get("sl_moved_to_tp1")

        intraday_only = bool(int(get_bot_settings().get("intraday_only", 1) or 0))
        should_close = is_future or intraday_only or (pnl_pct < 0 and not sl_in_be)

        try:
            if should_close:
                closed = await close_trade_safe(trade_id, "EOD", price)
                pnl    = trade_pnl(closed) if closed else pnl_pct
                pnl_e2 = "📈" if pnl >= 0 else "📉"
                await app.bot.send_message(
                    t["chat_id"],
                    f"🕐 <b>EOD - {ticker} закрыт</b>\n"
                    f"{'(фьючерс - перенос запрещён)' if is_future else ('(интрадей-режим: без переноса)' if intraday_only else '(минус без защиты SL)')}\n"
                    f"Цена: {fmt_price(price)} ₽\n"
                    f"{pnl_e2} Результат: {pnl:+.2f}%",
                    parse_mode="HTML"
                )
            else:
                
                sl_note = f"SL в б/у ({fmt_price(t['sl'])} ₽)" if sl_in_be else f"SL: {fmt_price(t['sl'])} ₽"
                await app.bot.send_message(
                    t["chat_id"],
                    f"🌙 <b>{ticker} {direction} - перенос на завтра</b>\n"
                    f"Цена: {fmt_price(price)} ₽  {pnl_e} {pnl_pct:+.2f}%\n"
                    f"{sl_note}\n"
                    f"<i>Сделка продолжается. Основные движения в 10:00 и 15:00 МСК.</i>",
                    parse_mode="HTML"
                )
        except Exception as e:
            logger.warning(f"EOD close/notify alert {ticker}: {e}")

_stale_carry_state: dict = {"done_date": None}

async def _close_stale_carryovers(app, fetch_price_fn) -> None:
    """Интрадей-режим: сделки, открытые в прошлые дни (EOD не отработал / остались со старых
    настроек), закрываются раз в день в основную сессию по текущей цене."""
    now = msk_now()
    if now.weekday() >= 5 or now.hour < 9 or now.hour >= 18:
        return
    if _stale_carry_state["done_date"] == now.date():
        return
    _stale_carry_state["done_date"] = now.date()
    trades = load_trades()
    for trade_id, t in list(trades.items()):
        if t.get("status") not in ("open", "tp1_hit", "tp2_hit"):
            continue
        try:
            opened = datetime.strptime(t.get("opened_at", ""), "%Y-%m-%dT%H:%M:%S").replace(tzinfo=timezone.utc)
        except Exception:
            continue
        if opened.astimezone(timezone(timedelta(hours=3))).date() >= now.date():
            continue
        ticker = t["ticker"]
        figi = (MOEX_STOCKS.get(ticker, ("",))[0] or FUTURES.get(ticker, ("",))[0])
        price = await fetch_price_fn(figi) if figi else None
        if not price:
            price = t["entry"]
        try:
            closed = await close_trade_safe(trade_id, "EOD", price)
            pnl = trade_pnl(closed) if closed else 0
            await app.bot.send_message(
                t["chat_id"],
                f"🕐 <b>{ticker} {t['direction']} - закрыт (хвост прошлого дня)</b>\n"
                f"Интрадей-режим: сделка не должна переходить на следующий день.\n"
                f"Цена: {fmt_price(price)} ₽ | Результат: {pnl:+.2f}%",
                parse_mode="HTML"
            )
        except Exception as e:
            logger.warning(f"stale carryover {ticker}: {e}")

async def monitor_trades_loop(app, fetch_price_fn):
    """Фоновый цикл мониторинга открытых сделок."""
    logger.info("Trade monitor started")
    while True:
        try:
            trades = load_trades()
            open_trades = {k: v for k, v in trades.items() if v["status"] in ("open", "tp1_hit", "tp2_hit")}

            if open_trades:
                for trade_id, t in list(open_trades.items()):
                    ticker = t["ticker"]
                    figi = None
                    if ticker in MOEX_STOCKS:
                        figi = MOEX_STOCKS[ticker][0]
                    elif ticker in FUTURES:
                        figi = FUTURES[ticker][0]

                    if not figi:
                        continue

                    price = await fetch_price_fn(figi)
                    if not price:
                        continue
                    alert_msg = await _check_trade(trade_id, t, price, trades_cache=trades)
                    if alert_msg:
                        try:
                            await app.bot.send_message(t["chat_id"], alert_msg, parse_mode="HTML")
                        except Exception as e:
                            logger.warning(f"Alert send failed: {e}")

            if int(get_bot_settings().get("intraday_only", 1) or 0):
                await _close_stale_carryovers(app, fetch_price_fn)

            now_msk = datetime.now(timezone.utc).astimezone(timezone(timedelta(hours=3)))
            if now_msk.hour == 23 and now_msk.minute >= 48:
                today_str = now_msk.strftime("%Y-%m-%d")
                
                r = _get_redis()
                should_run_eod = False
                if r:
                    try:
                        should_run_eod = bool(r.set(RK_LAST_EOD, today_str, nx=True, ex=3600))
                    except Exception as e:
                        logger.warning(f"EOD Redis SETNX failed: {e}")
                        
                        should_run_eod = getattr(monitor_trades_loop, "_last_eod_date", "") != today_str
                        if should_run_eod:
                            monitor_trades_loop._last_eod_date = today_str
                else:
                    should_run_eod = getattr(monitor_trades_loop, "_last_eod_date", "") != today_str
                    if should_run_eod:
                        monitor_trades_loop._last_eod_date = today_str

                if should_run_eod:
                    await _force_close_all(app, fetch_price_fn, MOEX_STOCKS)

        except Exception as e:
            logger.error(f"monitor_trades_loop: {e}")

        await asyncio.sleep(60)

DEFAULT_WATCHLIST = [
    "SBER", "GAZP", "LKOH", "GMKN", "ROSN", "NVTK", "YDEX", "TATN",
    "CHMF", "NLMK", "MOEX", "VTBR", "MGNT", "AFLT",
    
    "MAGN", "RUAL", "ALRS", "PLZL", "POSI", "OZON", "MTSS", "PHOR",
    "SNGS", "TRNFP", "IRAO", "HYDR", "FEES", "PIKK", "RTKM",

    # 🟢 Расширение вотчлиста (было 29 тикеров - на активном рынке этого
    # мало для реальной частоты интрадей-сигналов). Добавлены ликвидные
    # бумаги, которые уже были определены в MOEX_STOCKS (сектор/tier есть),
    # но не входили в дефолтный скан вообще - в том числе T (Т-Банк),
    # который раньше даже не сканировался автоматически.
    "T", "SBERP", "VKCO", "ASTR", "HEAD", "CIAN", "X5", "LENT",
    "MDMG", "FIXR", "SVCB", "BSPB", "CBOM", "SGZH", "SMLT", "LSRG",
    "MTLR", "RASP", "ENPG", "TATNP", "SNGSP", "RTKMP", "OGKB", "MSNG",
    "TGKA", "FLOT",
]

def load_watchlist() -> list[str]:
    """
    Загружает ватчлист. Никогда не должна тихо схлопываться до горстки
    тикеров - если данные битые, полностью отсутствуют, или в неожиданном
    формате, всегда возвращает полный DEFAULT_WATCHLIST (30 тикеров),
    а не куцый аварийный список.
    """
    try:
        data = _load_json(RK_WATCHLIST, WATCHLIST_FILE, [])
    except Exception as e:
        logger.warning(f"load_watchlist: _load_json упал ({e}), использую дефолт")
        return list(DEFAULT_WATCHLIST)

    if not isinstance(data, list):
        if data:  
            logger.warning(f"load_watchlist: данные не список (type={type(data).__name__}), "
                           f"использую дефолт")
        return list(DEFAULT_WATCHLIST)

    try:
        cleaned = [t.upper() for t in data if isinstance(t, str) and t.upper() in MOEX_STOCKS]
    except Exception as e:
        logger.warning(f"load_watchlist: ошибка обработки списка ({e}), использую дефолт")
        return list(DEFAULT_WATCHLIST)

    return cleaned if cleaned else list(DEFAULT_WATCHLIST)

def save_watchlist(tickers: list[str]):
    _save_json(RK_WATCHLIST, WATCHLIST_FILE, tickers)

def add_to_watchlist(ticker: str) -> tuple[bool, str]:
    ticker = ticker.upper().strip()
    if ticker not in MOEX_STOCKS:
        similar = [t for t in MOEX_STOCKS if t.startswith(ticker[:3])]
        hint = f" Похожие: {', '.join(similar[:4])}" if similar else ""
        return False, f"❌ Тикер {ticker} не найден в базе.{hint}"
    wl = load_watchlist()
    if ticker in wl:
        return False, f"ℹ️ {ticker} уже в ватчлисте."
    if len(wl) >= 100:
        return False, "⚠️ Максимум 100 инструментов. Сначала удали что-нибудь: /remove TICKER"
    wl.append(ticker)
    save_watchlist(wl)
    _, name, sector, *_ = MOEX_STOCKS[ticker]
    return True, f"✅ <b>{ticker}</b> ({name}, {sector}) добавлен в ватчлист.\nВсего: {len(wl)}/100"

def remove_from_watchlist(ticker: str) -> tuple[bool, str]:
    ticker = ticker.upper().strip()
    wl = load_watchlist()
    if ticker not in wl:
        return False, f"ℹ️ {ticker} не найден в твоём ватчлисте."
    wl.remove(ticker)
    save_watchlist(wl)
    return True, f"🗑 <b>{ticker}</b> удалён из ватчлиста. Осталось: {len(wl)}"

def get_msk_time() -> tuple[int, int, int]:
    now_utc = datetime.now(timezone.utc)
    now_msk = now_utc.astimezone(timezone(timedelta(hours=3)))
    return now_msk.weekday(), now_msk.hour, now_msk.minute

def msk_now() -> datetime:
    """
    Возвращает текущее время как datetime с явным смещением МСК (UTC+3).
    Использовать ВЕЗДЕ, где время подписывается '... МСК' в сообщениях -
    datetime.now() без таймзоны берёт локальное время сервера (обычно UTC
    на Railway), из-за чего подпись 'МСК' была враньём на 3 часа.
    """
    return datetime.now(timezone.utc).astimezone(timezone(timedelta(hours=3)))

def is_acceptable_entry_time(tf: str) -> tuple[bool, str]:
    if tf not in INTRADAY_TFS:
        return True, ""
    _, hour, minute = get_msk_time()
    current_minutes = hour * 60 + minute
    close_minutes = 23 * 60 + 50
    remaining_minutes = close_minutes - current_minutes

    if remaining_minutes <= 0:
        return False, "Сессия уже закрыта."
    if tf == "1h" and remaining_minutes < 180:
        return False, f"⚠️ До закрытия сессии менее 3 часов ({remaining_minutes} мин)."
    elif tf == "15m" and remaining_minutes < 90:
        return False, f"⚠️ До закрытия сессии менее 1.5 часов ({remaining_minutes} мин)."
    elif tf == "5m" and remaining_minutes < 45:
        return False, f"⚠️ До закрытия сессии менее 45 минут."
    return True, ""

def _tinkoff_headers() -> dict:
    return {
        "Authorization": f"Bearer {TINKOFF_TOKEN}",
        "Content-Type": "application/json",
    }

_usd_rub_rate: float = 0.0
_usd_rub_ts:   float = 0.0

async def fetch_last_price_tinkoff(figi: str, urgent: bool = False) -> float | None:
    try:
        await (_at_rate_limiter if urgent else _tinkoff_rate_limiter).acquire()
        session = _get_http_session()
        async with session.post(
            f"{TINKOFF_API}/tinkoff.public.invest.api.contract.v1.MarketDataService/GetLastPrices",
            headers=_tinkoff_headers(), json={("figi" if figi.startswith("BBG") else "instrument_id"): [figi]},
        ) as r:
            if r.status != 200:
                error_text = await r.text()
                logger.warning(f"Tinkoff last price {figi}: HTTP {r.status} - {error_text[:200]}")
                return None
            data = await r.json()
            prices = data.get("lastPrices", [])
            if prices:
                p = prices[0]["price"]
                return float(p.get("units", 0)) + float(p.get("nano", 0)) / 1e9
    except Exception as e:
        logger.warning(f"Tinkoff last price {figi}: {e}")
    return None

async def _get_usd_rub() -> float:
    """Получаем курс USD/RUB через Tinkoff - USDRUBF фьючерс или CNYRUB_TOM."""
    global _usd_rub_rate, _usd_rub_ts
    now = time.time()
    if _usd_rub_rate > 0 and now - _usd_rub_ts < 300:
        return _usd_rub_rate
    
    usd_figi = "BBG0013HGFT4"
    try:
        price = await fetch_last_price_tinkoff(usd_figi)
        if price and price > 10:
            _usd_rub_rate = price
            _usd_rub_ts   = now
            return price
    except Exception:
        pass
    return _usd_rub_rate if _usd_rub_rate > 0 else 90.0  

# Документированные максимальные периоды GetCandles (дней). Если API ответит 400 на более
# широкий запрос - один раз повторяем в пределах документированного максимума.
_TINKOFF_DOC_MAX_DAYS = {
    "CANDLE_INTERVAL_5_MIN": 1,
    "CANDLE_INTERVAL_15_MIN": 1,
    "CANDLE_INTERVAL_HOUR": 7,
}

async def _fetch_candles_tinkoff_raw(figi: str, interval: str, limit: int, ttl: int = 120,
                                     dt_from_arg: datetime | None = None,
                                     dt_to_arg: datetime | None = None) -> pd.DataFrame | None:
    """ttl - время жизни кэша, сек. dt_from_arg/dt_to_arg (naive UTC) - явный период (без кэша)."""
    cache_key = f"candles_{figi}_{interval}_{limit}"
    now = time.time()
    if dt_from_arg is None and cache_key in _cache and now - _cache[cache_key]["ts"] < ttl:
        return _cache[cache_key]["df"]
    _period_retried = False

    # ИСПРАВЛЕНИЕ: Увеличиваем период для 4h и 1h свечей, чтобы набралось >30 свечей для расчета тренда
    max_days_by_interval = {
        "CANDLE_INTERVAL_1_MIN":   1,
        "CANDLE_INTERVAL_5_MIN":   1,
        "CANDLE_INTERVAL_15_MIN":  2,   # 2 дня = ~50 свечей
        "CANDLE_INTERVAL_HOUR":    7,   # 7 дней (документированный максимум) = ~85 свечей с вечеркой
        "CANDLE_INTERVAL_4_HOUR":  30,  # 30 дней = ~70 свечей (достаточно для EMA20/EMA50)
        "CANDLE_INTERVAL_DAY":     90,
        "CANDLE_INTERVAL_WEEK":   180,
    }
    delta_days = max_days_by_interval.get(interval, 2)

    _utcnow = datetime.now(timezone.utc).replace(tzinfo=None)
    dt_from = _utcnow - timedelta(days=delta_days)
    dt_to = _utcnow
    if dt_from_arg is not None:
        dt_from = dt_from_arg
        dt_to = dt_to_arg or _utcnow

    id_field = "figi" if figi.startswith("BBG") else "instrument_id"
    body = {
        id_field: figi,
        "from": dt_from.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "to": dt_to.strftime("%Y-%m-%dT%H:%M:%SZ"),
        "interval": interval,
    }

    try:
        data = None
        session = _get_http_session()
        for attempt in range(3):
            await _tinkoff_rate_limiter.acquire()
            async with session.post(
                f"{TINKOFF_API}/tinkoff.public.invest.api.contract.v1.MarketDataService/GetCandles",
                headers=_tinkoff_headers(), json=body,
            ) as r:
                if r.status == 429:
                    wait = 2 ** attempt
                    logger.warning(f"Tinkoff 429 {figi}, retry {attempt+1} in {wait}s")
                    await asyncio.sleep(wait)
                    continue
                if r.status != 200:
                    error_text = await r.text()
                    logger.warning(f"Tinkoff candles {figi} [{interval}]: HTTP {r.status} - {error_text[:200]}")
                    if r.status == 404 and "50002" in error_text:        # инструмент не найден: FIGI устарел (редомициляция, смена кода)
                        asyncio.create_task(heal_figi(figi))
                    _doc_max = _TINKOFF_DOC_MAX_DAYS.get(interval)
                    if (r.status == 400 and not _period_retried and dt_from_arg is None
                            and _doc_max and _doc_max < delta_days):
                        _period_retried = True
                        body["from"] = (dt_to - timedelta(days=_doc_max)).strftime("%Y-%m-%dT%H:%M:%SZ")
                        continue
                    return None
                data = await r.json()
                break
        if data is None:
            return None
    except Exception as e:
        logger.error(f"Tinkoff candles {figi}: {e}")
        return None

    candles = data.get("candles", [])
    if not candles:
        logger.warning(f"Tinkoff candles {figi} [{interval}]: пустой ответ - нет свечей в данных")
        return None

    rows = []
    for c in candles:
        try:
            def units_nano(q):
                return float(q.get("units", 0)) + float(q.get("nano", 0)) / 1e9
            rows.append({
                "timestamp": pd.Timestamp(c["time"]),
                "open": units_nano(c["open"]),
                "high": units_nano(c["high"]),
                "low": units_nano(c["low"]),
                "close": units_nano(c["close"]),
                "volume": float(c.get("volume", 0)),
            })
        except Exception:
            continue

    if not rows:
        return None

    df = pd.DataFrame(rows).sort_values("timestamp").reset_index(drop=True)
    df = df.tail(limit)

    currency = _instrument_currency.get(figi, "rub").lower()
    if currency == "usd":
        rate = await _get_usd_rub()
        if rate > 10:
            for col in ("open", "high", "low", "close"):
                df[col] = df[col] * rate
            logger.debug(f"Converted {figi} prices USD→RUB at rate {fmt_price(rate)}")

    if dt_from_arg is None:
        _cache[cache_key] = {"df": df, "ts": now}
    return df

async def fetch_candles_tinkoff(figi: str, interval: str, limit: int, ttl: int = 120,
                                dt_from_arg: datetime | None = None,
                                dt_to_arg: datetime | None = None) -> pd.DataFrame | None:
    df = await _fetch_candles_tinkoff_raw(figi, interval, limit, ttl, dt_from_arg, dt_to_arg)
    if dt_from_arg is None:          # исторические выборки (трекер/профили) в сторож не считаем
        health_note(df is not None)
    return df

# === MOEX ISS fallback for candles ===
# ISS отдаёт свечи ТОЛЬКО 1, 10, 60 минут и день/неделя (iss.moex.com), и без подписки - с задержкой 15 минут.
# Раньше 5m и 15m подменялись 10-минутками, а 4h - часовыми, и бот считал их «своими» (EMA/ATR/время свечи/объём по
# времени суток - всё не то). Теперь запасной источник отвечает только там, где детализация настоящая;
# для внутридневных 5m/15m/4h возвращает None (лучше пропустить бумагу, чем торговать по подмене и по данным 15-минутной давности).
_MOEX_INTERVAL_MAP = {
    "CANDLE_INTERVAL_1_MIN": 1,
    "CANDLE_INTERVAL_HOUR": 60,
    "CANDLE_INTERVAL_DAY": 24,
    "CANDLE_INTERVAL_WEEK": 7,
}

async def _is_futures_ticker(ticker: str) -> bool:
    """Определяет, является ли тикер фьючерсом (есть в словаре FUTURES)."""
    return ticker in FUTURES

async def fetch_candles_moex(ticker: str, interval: str, limit: int) -> pd.DataFrame | None:
    """Fallback: загружает свечи с MOEX ISS когда Tinkoff API недоступен.
    Поддерживает акции (TQBR) и фьючерсы (FORTS)."""
    moex_interval = _MOEX_INTERVAL_MAP.get(interval)
    if moex_interval is None:
        logger.warning(f"MOEX ISS не отдаёт {interval} (только 1/60 мин, день, неделя) - запасной источник для {ticker} не используется")
        return None
    _utcnow = datetime.now(timezone.utc).replace(tzinfo=None)
    # ISS отдаёт свечи от СТАРЫХ к НОВЫМ, максимум 500 за запрос. Период подбираем
    # под интервал и дочитываем страницы, иначе tail(limit) вернул бы месячную давность.
    _days_by_interval = {1: 3, 10: 7, 60: 30, 24: 450, 7: 800}
    dt_from = _utcnow - timedelta(days=_days_by_interval.get(moex_interval, 7))
    dt_to = _utcnow
    dt_from_str = dt_from.strftime("%Y-%m-%d")
    dt_to_str = dt_to.strftime("%Y-%m-%d")

    if await _is_futures_ticker(ticker):
        base = f"https://iss.moex.com/iss/engines/futures/markets/forts/securities/{ticker}"
    else:
        base = f"https://iss.moex.com/iss/engines/stock/markets/shares/boards/TQBR/securities/{ticker}"

    raw = []
    columns = None
    try:
        for _page in range(8):  # защита от бесконечного цикла (до 4000 свечей)
            url = (
                f"{base}/candles.json?interval={moex_interval}"
                f"&from={dt_from_str}&till={dt_to_str}"
                f"&start={len(raw)}&iss.meta=off"
            )
            async with _get_http_session().get(url, timeout=aiohttp.ClientTimeout(total=10)) as r:
                if r.status != 200:
                    logger.warning(f"MOEX candles {ticker}: HTTP {r.status}")
                    if not raw:
                        return None
                    break
                data = await r.json()
            page = data.get("candles", {}).get("data", [])
            if columns is None:
                columns = data.get("candles", {}).get("columns")
            raw.extend(page)
            if len(page) < 500:
                break
    except Exception as e:
        logger.debug(f"MOEX candles {ticker}: {e}")
        if not raw:
            return None

    if not raw or not columns:
        logger.debug(f"MOEX candles {ticker}: нет данных")
        return None

    rows = []
    for row in raw:
        try:
            rows.append({
                "timestamp": (pd.Timestamp(row[columns.index("begin")]).tz_localize("Europe/Moscow").tz_convert("UTC") if pd.Timestamp(row[columns.index("begin")]).tzinfo is None else pd.Timestamp(row[columns.index("begin")]).tz_convert("UTC")),
                "open": float(row[columns.index("open")]),
                "high": float(row[columns.index("high")]),
                "low": float(row[columns.index("low")]),
                "close": float(row[columns.index("close")]),
                "volume": float(row[columns.index("volume")]),
            })
        except Exception:
            continue

    if not rows:
        return None

    df = pd.DataFrame(rows).sort_values("timestamp").reset_index(drop=True)
    df = df.tail(limit)
    # Конвертация USD→RUB для долларовых фьючерсов
    if ticker in FUTURES_USD_PRICED and FUT_CONVERT_USD:
        rate = await _get_usd_rub()
        if rate > 10:
            for col in ("open", "high", "low", "close"):
                df[col] = df[col] * rate
            logger.debug(f"MOEX ISS {ticker}: USD→RUB at rate {fmt_price(rate)}")
    logger.info(f"MOEX candles {ticker}: загружено {len(df)} свечей (MOEX ISS fallback)")
    if moex_interval in (1, 60):
        df.attrs["delayed_min"] = 15            # ISS без подписки: данные с задержкой 15 минут
    return df

_data_fail_counts: dict = {"daily": 0, "htf": 0}

def _data_fail(kind: str, ticker: str) -> None:
    """Счётчик провалов загрузки дневок/старшего ТФ. По логам раньше было не видно, что
    HTF и дневной ATR не считались ни для одного тикера."""
    n = _data_fail_counts.get(kind, 0) + 1
    _data_fail_counts[kind] = n
    if n in (1, 5, 20) or n % 100 == 0:
        logger.warning(f"data_fail[{kind}] #{n}: нет данных для {ticker} (Tinkoff и MOEX ISS) - "
                       f"проверки по {kind} пропущены")

def _drop_forming_candle(df: pd.DataFrame, tf_min: int = 15) -> pd.DataFrame:
    """Убирает последнюю свечу ТОЛЬКО если она ещё формируется. Скан теперь стартует через ~20 сек
    после закрытия свечи; если API ещё не отдал новую формирующуюся свечу, слепое iloc[:-1]
    выбросило бы только что закрытую - и сигнал опоздал бы ещё на 15 минут."""
    try:
        ts = pd.Timestamp(df["timestamp"].iloc[-1])
        if ts.tzinfo is None:
            ts = ts.tz_localize("UTC")
        if ts + pd.Timedelta(minutes=tf_min) <= pd.Timestamp.now(tz="UTC"):
            return df.copy()
    except Exception:
        pass
    return df.iloc[:-1].copy()

async def fetch_daily_candles(ticker: str, figi: str) -> pd.DataFrame | None:
    """Дневки: кэш 30 мин (внутри дня они почти не меняются) + fallback на MOEX ISS."""
    df = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_DAY", 30, ttl=1800)
    if df is not None and len(df) >= 5:
        return df
    try:
        df_m = await fetch_candles_moex(ticker, "CANDLE_INTERVAL_DAY", 30)
        if df_m is not None and len(df_m) >= 5:
            return df_m
    except Exception as e:
        logger.debug(f"fetch_daily_candles {ticker}: MOEX fallback: {e}")
    _data_fail("daily", ticker)
    return df

async def fetch_stock_data(ticker: str, tf: str = DEFAULT_TF):
    info = MOEX_STOCKS.get(ticker.upper())
    if not info:
        return None, None
    figi, name, sector, *_ = info
    interval, _, limit = TF_MAP.get(tf, TF_MAP[DEFAULT_TF])
    df = await fetch_candles_tinkoff(figi, interval, limit)

    if df is None or len(df) < 20:
        # Пробуем MOEX ISS как fallback
        logger.info(f"fetch_stock_data {ticker}: Тинькофф отдал {len(df) if df is not None else 0} свечей, пробую MOEX ISS...")
        try:
            df_moex = await fetch_candles_moex(ticker, interval, limit)
            if df_moex is not None and len(df_moex) >= 20:
                df = df_moex
                logger.info(f"fetch_stock_data {ticker}: использован MOEX ISS fallback ({len(df)} свечей)")
            else:
                logger.warning(f"fetch_stock_data {ticker}: данных нет даже через MOEX ISS. "
                               f"Свечей: {len(df_moex) if df_moex is not None else 0}")
                return None, {"figi": figi, "name": name, "sector": sector, "ticker": ticker}
        except Exception as moex_err:
            logger.error(f"MOEX ISS fallback error for {ticker}: {moex_err}")
            return None, {"figi": figi, "name": name, "sector": sector, "ticker": ticker}

    if df is not None and len(df) >= 20:
        median_close = float(df["close"].tail(20).median())
        if median_close > 0:
            bad_mask = (df["close"] < median_close / 5) | (df["close"] > median_close * 5)
            if bad_mask.any():
                n_bad = int(bad_mask.sum())
                logger.warning(f"fetch_stock_data {ticker}: отсечено {n_bad} глитч-свечей "
                               f"(медиана {fmt_price(median_close)}, аномалия за пределами x5)")
                df = df[~bad_mask].reset_index(drop=True)

    return df, {"figi": figi, "name": name, "sector": sector, "ticker": ticker}

async def fetch_imoex_index_candles(days: int = 1, interval: int = 60) -> pd.DataFrame | None:
    """
    Настоящие свечи индекса IMOEX через MOEX ISS.

    Раньше вместо индекса использовалась акция самой Мосбиржи (тикер "MOEX",
    FIGI BBG004S68507) как "прокси рынка" - но это акция конкретной
    компании-биржи, её цена зависит от прибыли биржи (комиссии, объёмы
    торгов), а не от рынка в целом. У Tinkoff API нет нормальных свечей по
    индексам, поэтому берём напрямую с MOEX ISS - там индекс IMOEX отдаётся
    честно, без прокси.

    interval (код MOEX ISS): 1=1мин, 10=10мин, 60=1час, 24=1день.
    """
    cache_key = f"imoex_iss_{interval}_{days}"
    now = time.time()
    if cache_key in _cache and now - _cache[cache_key]["ts"] < 300:
        return _cache[cache_key]["val"]
    try:
        session = _get_http_session()
        till = datetime.now(timezone.utc)
        frm = till - timedelta(days=days)
        url = "https://iss.moex.com/iss/engines/stock/markets/index/securities/IMOEX/candles.json"
        params = {"from": frm.strftime("%Y-%m-%d"), "till": till.strftime("%Y-%m-%d"), "interval": interval}
        async with session.get(url, params=params) as r:
            if r.status != 200:
                logger.warning(f"fetch_imoex_index_candles: HTTP {r.status}")
                return None
            data = await r.json()

        block = data.get("candles", {})
        cols  = block.get("columns", [])
        rows  = block.get("data", [])
        if not rows or not cols:
            return None

        df = pd.DataFrame(rows, columns=cols)
        rename = {"begin": "timestamp"}
        df = df.rename(columns=rename)
        for c in ("open", "high", "low", "close"):
            if c in df.columns:
                df[c] = pd.to_numeric(df[c], errors="coerce")
        df["timestamp"] = pd.to_datetime(df["timestamp"])
        keep = [c for c in ("timestamp", "open", "high", "low", "close") if c in df.columns]
        df = df[keep].dropna()
        if df.empty:
            return None

        _cache[cache_key] = {"val": df, "ts": now}
        return df
    except Exception as e:
        logger.warning(f"fetch_imoex_index_candles: {e}")
        return None

async def fetch_imoex_regime() -> dict:
    cache_key = "imoex_regime"
    now = time.time()
    if cache_key in _cache and now - _cache[cache_key]["ts"] < 1200:
        return _cache[cache_key]["val"]
    try:
        df = await fetch_imoex_index_candles(days=250, interval=24)  # дневные свечи, ~250 торговых дней
        if df is None or len(df) < 30:
            raise ValueError("Недостаточно данных для IMOEX")

        close = df["close"].values
        price = close[-1]
        s = pd.Series(close)
        ema20 = float(s.ewm(span=20).mean().iloc[-1])
        ema50 = float(s.ewm(span=50).mean().iloc[-1])
        ema50_arr = s.ewm(span=50).mean().values
        slope_10d = (ema50_arr[-1] - ema50_arr[-10]) / ema50_arr[-10] * 100
        slope_20d = (ema50_arr[-1] - ema50_arr[-20]) / ema50_arr[-20] * 100

        is_bull = price > ema20 > ema50 and slope_10d > 0.05
        is_bear = price < ema20 < ema50 and slope_10d < -0.05

        if is_bull:
            strong = slope_20d > 1.5
            regime = "bull"
            label = ("🟢🟢 IMOEX: сильный бычий тренд" if strong else "🟢 IMOEX: умеренный бычий тренд")
        elif is_bear:
            strong = slope_20d < -1.5
            regime = "bear"
            label = ("🔴🔴 IMOEX: нисходящий тренд" if strong else "🔴 IMOEX: локальная слабость рынка")
        else:
            regime = "neutral"
            label = "⚪ IMOEX: консолидация / боковой рынок"

        result = {
            "regime": regime, "label": label,
            "price": round(price, 2), "ema20": round(ema20, 2), "ema50": round(ema50, 2),
            "slope_10d": round(slope_10d, 3), "slope_20d": round(slope_20d, 3),
            "ticker_used": "IMOEX",
        }
        _cache[cache_key] = {"val": result, "ts": now}
        return result
    except Exception as e:
        logger.warning(f"fetch_imoex_regime: {e}")
        fallback = {"regime": "neutral", "label": "⚪ IMOEX: тренд неопределен",
                     "price": 0, "ema20": 0, "ema50": 0, "slope_10d": 0, "slope_20d": 0, "ticker_used": "MOEX"}
        _cache[cache_key] = {"val": fallback, "ts": now - 900}
        return fallback

def load_calendar_events() -> list:
    try:
        return _load_json(RK_CALENDAR, CALENDAR_FILE, [])
    except Exception:
        return []

def save_calendar_events(events: list):
    _save_json(RK_CALENDAR, CALENDAR_FILE, events)

def get_upcoming_events(hours_ahead: int = 4) -> list:
    events = load_calendar_events()
    now = datetime.now(timezone.utc)
    upcoming = []
    for ev in events:
        try:
            ev_time = datetime.fromisoformat(ev["datetime_utc"])
            if ev_time.tzinfo is None:
                ev_time = ev_time.replace(tzinfo=timezone.utc)
            diff_h = (ev_time - now).total_seconds() / 3600
            if -1 < diff_h <= hours_ahead:
                ev["hours_ahead"] = round(diff_h, 1)
                upcoming.append(ev)
        except Exception:
            continue
    return sorted(upcoming, key=lambda x: x["hours_ahead"])

def check_dividend_cutoff(ticker: str) -> dict:
    """
    Специальная проверка дивидендной отсечки для конкретного тикера.

    Логика:
    - В день отсечки цена гэпит вниз на размер дивиденда (T+1 расчёты -
      реестр закрывается, новый покупатель уже не получает выплату).
      Это не риск, это МЕХАНИЧЕСКОЕ движение биржи, известное заранее.
    - Окно предупреждения - 3 торговых дня вперёд (в отличие от общего
      check_calendar_block с окном 2 часа - отсечка не сюрприз, она в
      календаре за недели, нет смысла узнавать о ней в последний момент).
    - LONG перед отсечкой - жёстко блокируется (гарантированный гэп вниз).
    - Если отсечка была вчера/сегодня утром - движение уже произошло,
      это ИНФОРМАЦИЯ, а не блок (цена уже скорректировалась).

    Возвращает:
        block:        True если нужно жёстко заблокировать LONG вход
        already_passed: True если отсечка уже прошла (гэп уже был)
        days_until:    дней до отсечки (может быть отрицательным если прошла)
        dividend_info: строка с описанием для алерта
    """
    events = load_calendar_events()
    now = datetime.now(timezone.utc)
    ticker_upper = ticker.upper()

    relevant = []
    for ev in events:
        if ev.get("type") != "dividend_cutoff":
            continue
        if ticker_upper not in [t.upper() for t in ev.get("tickers", [])]:
            continue
        try:
            ev_time = datetime.fromisoformat(ev["datetime_utc"])
            if ev_time.tzinfo is None:
                ev_time = ev_time.replace(tzinfo=timezone.utc)
            days_diff = (ev_time - now).total_seconds() / 86400
            relevant.append((ev, ev_time, days_diff))
        except Exception:
            continue

    if not relevant:
        return {"block": False, "already_passed": False, "days_until": None,
                "dividend_info": ""}

    ev, ev_time, days_diff = min(relevant, key=lambda x: abs(x[2]))

    if days_diff < -0.5:
        return {
            "block": False, "already_passed": True,
            "days_until": round(days_diff, 1),
            "dividend_info": f"Отсечка была {ev_time.strftime('%d.%m')} - гэп уже отыгран",
        }

    if days_diff <= 4.5:
        raw_name = ev.get("name", "")
        div_amount = ""
        if "(" in raw_name and ")" in raw_name:
            div_amount = raw_name.split("(")[-1].rstrip(")")
        amount_str = f" ({div_amount})" if div_amount else ""
        return {
            "block": True, "already_passed": False,
            "days_until": round(days_diff, 1),
            "dividend_info": f"⚠️ Дивидендная отсечка {ev_time.strftime('%d.%m')}{amount_str}",
        }

    return {"block": False, "already_passed": False,
            "days_until": round(days_diff, 1), "dividend_info": ""}

def check_calendar_block(ticker: str = "") -> dict:
    upcoming = get_upcoming_events(hours_ahead=2)
    if not upcoming:
        return {"block": False, "warning": "", "events": [], "score_penalty": 0}
    relevant = []
    for ev in upcoming:
        tickers = ev.get("tickers", [])
        impact  = ev.get("impact", "low")
        if (not tickers or ticker.upper() in [t.upper() for t in tickers]
                or impact in ("high", "critical")):
            relevant.append(ev)
    if not relevant:
        return {"block": False, "warning": "", "events": [], "score_penalty": 0}

    block_events = [e for e in relevant
                    if e["impact"] in ("high", "critical") and e["hours_ahead"] <= 0.5]

    score_penalty = 0
    for ev in relevant:
        h = ev["hours_ahead"]
        if h <= 2:
            if ev["impact"] == "critical":
                score_penalty = max(score_penalty, 25)
            elif ev["impact"] == "high":
                score_penalty = max(score_penalty, 15)
            elif ev["impact"] == "medium":
                score_penalty = max(score_penalty, 5)

    warnings = []
    for ev in relevant[:3]:
        h = ev["hours_ahead"]
        time_str = (f"{abs(h)*60:.0f}м назад" if h < 0 else
                    f"через {h*60:.0f} мин" if h < 1 else f"через {h:.1f} ч")
        imp_e = {"critical": "\U0001f534", "high": "\U0001f7e0", "medium": "\U0001f7e1"}.get(ev["impact"], "\u26aa")
        warnings.append(f"{imp_e} {ev['name']} - {time_str}")

    return {
        "block": len(block_events) > 0,
        "warning": "\n".join(warnings),
        "events": relevant,
        "score_penalty": score_penalty
    }

async def fetch_moex_dividends() -> list:
    events = []
    url = "https://iss.moex.com/iss/statistics/engines/stock/markets/shares/dividends.json"
    try:
        timeout = aiohttp.ClientTimeout(total=15)
        connector = aiohttp.TCPConnector(ssl=_TRUSTED_SSL_CTX)
        async with aiohttp.ClientSession(timeout=timeout, connector=connector) as session:
            async with session.get(url) as r:
                if r.status != 200:
                    return []
                data = await r.json(content_type=None)
                columns = data.get("dividends", {}).get("columns", [])
                rows    = data.get("dividends", {}).get("data", [])
                if not columns or not rows:
                    return []
                col_idx = {c: i for i, c in enumerate(columns)}
                now = datetime.now(timezone.utc)
                for row in rows[:100]:
                    try:
                        ticker_val   = str(row[col_idx["secid"]])
                        cutoff_date  = str(row[col_idx["registryclosedate"]])
                        dividend_val = row[col_idx["value"]]
                        if not cutoff_date or cutoff_date == "None":
                            continue
                        ev_dt = datetime.strptime(cutoff_date, "%Y-%m-%d").replace(
                            hour=7, tzinfo=timezone.utc)
                        if ev_dt < now - timedelta(days=1):
                            continue
                        events.append({
                            "name":         f"Дивидендная отсечка {ticker_val} ({dividend_val} руб.)",
                            "datetime_utc": ev_dt.isoformat(),
                            "impact":       "high",
                            "tickers":      [ticker_val],
                            "type":         "dividend_cutoff",
                            "source":       "moex",
                        })
                    except Exception:
                        continue
    except Exception as e:
        logger.warning(f"MOEX dividends fetch: {e}")
    return events

def get_cbr_dates_2026() -> list:
    """Заседания ЦБ РФ 2026-2027 (Ключевая ставка)."""
    cbr_dates = [
        "2026-02-13", "2026-03-20", "2026-04-24", "2026-06-05",
        "2026-07-24", # <-- ЗАСЕДАНИЕ ЦБ В ЭТУ ПЯТНИЦУ!
        "2026-09-11", "2026-10-23", "2026-12-18",
        "2027-02-12", "2027-03-19", "2027-04-23", "2027-06-04",
        "2027-07-23", "2027-09-10", "2027-10-22", "2027-12-17",
    ]
    events = []
    now = datetime.now(timezone.utc)
    for d in cbr_dates:
        try:
            # Решение по ставке объявляется в 13:30 МСК (10:30 UTC)
            ev_dt = datetime.strptime(d, "%Y-%m-%d").replace(hour=10, minute=30, tzinfo=timezone.utc)
            if ev_dt < now - timedelta(days=1):
                continue
            events.append({
                "name":         "🏦 Заседание ЦБ РФ — ключевая ставка",
                "datetime_utc": ev_dt.isoformat(),
                "impact":       "critical",
                "tickers":      [],
                "type":         "cbr_rate",
                "source":       "cbr",
                "note":         "Волатильность аномальная. Не торговать за 2ч до и 1ч после!",
            })
        except Exception:
            continue
    return events

async def fetch_moex_reports() -> list:
    events = []
    url = "https://iss.moex.com/iss/statistics/engines/stock/markets/shares/securities/reports.json"
    try:
        timeout = aiohttp.ClientTimeout(total=10)
        connector = aiohttp.TCPConnector(ssl=_TRUSTED_SSL_CTX)
        async with aiohttp.ClientSession(timeout=timeout, connector=connector) as session:
            async with session.get(url, params={"limit": 50}) as r:
                if r.status != 200:
                    return []
                data = await r.json(content_type=None)
                cols = data.get("reports", {}).get("columns", [])
                rows = data.get("reports", {}).get("data", [])
                if not cols or not rows:
                    return []
                idx = {c: i for i, c in enumerate(cols)}
                now = datetime.now(timezone.utc)
                for row in rows:
                    try:
                        ticker   = str(row[idx.get("secid", 0)])
                        rep_date = str(row[idx.get("reportdate", 1)])
                        rep_type = str(row[idx.get("reporttype", 2)])
                        if not rep_date or rep_date == "None":
                            continue
                        ev_dt = datetime.strptime(rep_date[:10], "%Y-%m-%d").replace(
                            hour=6, tzinfo=timezone.utc)
                        if ev_dt < now - timedelta(days=1) or ev_dt > now + timedelta(days=14):
                            continue
                        impact = "high" if "МСФО" in rep_type or "IFRS" in rep_type.upper() else "medium"
                        events.append({
                            "name":         f"📋 Отчёт {ticker} - {rep_type}",
                            "datetime_utc": ev_dt.isoformat(),
                            "impact":       impact,
                            "tickers":      [ticker],
                            "type":         "earnings",
                            "source":       "moex",
                        })
                    except Exception:
                        continue
    except Exception as e:
        logger.debug(f"MOEX reports: {e}")
    return events

async def auto_update_figi_loop():
    """Обновляем FIGI раз в 24 часа - не при каждом старте."""
    await asyncio.sleep(60)  
    while True:
        try:
            count, err, updated_list, not_found_list, fut_count = await update_figi_data()
            if count:
                nf_str = f", не найдены: {', '.join(not_found_list[:10])}" if not_found_list else ""
                logger.info(f"Auto FIGI update: stocks {len(updated_list)} OK, futures {fut_count} OK{nf_str}")
            if err:
                logger.warning(f"Auto FIGI update error: {err}")
        except Exception as e:
            logger.warning(f"Auto FIGI update exception: {e}")
        await asyncio.sleep(86400)  

async def auto_update_futures_loop():
    """
    Обновляет FIGI фьючерсов каждые 6 часов.

    Раньше fetch_nearest_futures() вызывалась ОДИН раз при старте бота и
    больше никогда - если процесс не перезапускался в момент квартальной
    экспирации (март/июнь/сентябрь/декабрь, 15 число), FIGI в памяти
    оставались привязаны к уже истёкшему контракту, и Tinkoff API переставал
    отдавать по нему данные - фьючерсы просто переставали приходить.
    """
    while True:
        try:
            result = await fetch_nearest_futures()
            if result:
                logger.info(f"Futures auto-refresh: {len(result)} base assets updated")
        except Exception as e:
            logger.warning(f"auto_update_futures_loop: {e}")
        await asyncio.sleep(6 * 3600)  

async def auto_update_calendar():
    try:
        cbr_events = get_cbr_dates_2026()
        div_events = await fetch_moex_dividends()
        rep_events = await fetch_moex_reports()

        all_events = cbr_events + div_events + rep_events

        seen = set()
        unique = []
        for ev in all_events:
            key = f"{ev['name']}_{ev['datetime_utc'][:10]}"
            if key not in seen:
                seen.add(key)
                unique.append(ev)

        save_calendar_events(unique)
        logger.info(f"Calendar updated: {len(cbr_events)} ЦБ + {len(div_events)} дивиденды + {len(rep_events)} отчёты = {len(unique)} событий")
        return len(unique)
    except Exception as e:
        logger.error(f"auto_update_calendar: {e}")
        return 0

RSSHUB_URL = os.getenv("RSSHUB_URL", "https://rsshub.app").strip().rstrip("/")
if RSSHUB_URL and not RSSHUB_URL.startswith(("http://", "https://")):
    RSSHUB_URL = "https://" + RSSHUB_URL

def _tg(channel: str) -> str:
    """Строит URL Telegram-канала через текущий RSSHub инстанс."""
    return f"{RSSHUB_URL}/telegram/channel/{channel}"

RSS_SOURCE_TIER = {
    "www.moex.com":           1,
    "www.interfax.ru":        1,
    "tass.ru":                1,
    "www.kommersant.ru":      2,
    "smart-lab.ru":           2,
}

RUSSIAN_NEWS_RSS = [
    # 1. Официальные деловые СМИ России (Топ-1)
    "https://www.moex.com/export/news.aspx?cat=100",      # все новости (адрес с официальной страницы RSS Мосбиржи; прежний mode=rss устарел)
    "https://www.interfax.ru/rss.asp",
    "https://tass.ru/rss/v2.xml",
    "https://www.kommersant.ru/RSS/news.xml",
    "https://www.vedomosti.ru/rss/news",                # <-- ДОБАВЛЕНО: Ведомости (Инсайды и налоги)
    "https://smart-lab.ru/rss/",
    "https://1prime.ru/export/rss2/index.xml",           # ПРАЙМ (Главное фин. агентство)
    "https://www.finam.ru/analysis/conews/rsspoint/",   # Финам
    "https://bcs-express.ru/rss",                        # <-- ДОБАВЛЕНО: БКС Экспресс (Отчёты и дивы)
    "https://rssexport.rbc.ru/rbcnews/news/30/full.rss", # РБК

    # 2. Ваш личный RSSHub на Railway (Топ-10 Telegram-каналов)
    _tg("interfaxonline"),   
    _tg("markettwits"),      # #1 интрадей-канал
    _tg("bbbreaking"),       # <-- ДОБАВЛЕНО: Раньше всех (Самый быстрый макро-канал)
    _tg("rosbiznessman"),    
    _tg("moexpert"),         
    _tg("smartlabonline"),   
    _tg("russianmacro"),     
    _tg("selfinvestor"),     
    _tg("banksta"),          # <-- ДОБАВЛЕНО: Банкста (Банки и ЦБ)
]

COMMODITY_NEWS_RSS = [
    # Мировые сырьевые и макро-ленты
    "https://oilprice.com/rss/main",
    "https://www.mining.com/feed/",
    "https://www.kitco.com/news/rss/kitco-news",
    "https://www.marketwatch.com/rss/topstories",
    "https://finance.yahoo.com/rss/2.0/headline?s=CL=F,GC=F,SI=F,HG=F",
    "https://www.investing.com/rss/news_11.rss",        # <-- ДОБАВЛЕНО: Мировое сырьё (Investing)
]

COMMODITY_SECTOR_MAP: dict[str, list[str]] = {
    "нефтегаз": [
        
        "oil", "crude", "brent", "wti", "opec", "natural gas", "lng",
        "energy", "barrel", "petroleum", "refinery", "pipeline",
        "urals", "oil price", "oil production", "oil demand",
        
        "iran", "hormuz", "strait of hormuz", "saudi arabia", "aramco",
        "venezuela", "libya", "iraq", "kuwait", "opec+",
        "tanker", "oil sanctions", "energy crisis", "fuel supply",
        "middle east conflict", "gulf tension", "red sea",
    ],
    "металлы": [
        "steel", "aluminium", "aluminum", "nickel", "copper", "iron ore",
        "metal", "mining", "palladium", "platinum", "cobalt",
        "stainless", "hot-rolled", "cold-rolled", "rebar",
        
        "lme ban", "london metal exchange", "metal sanctions",
        "china export ban", "rare earth ban", "nickel sanctions",
    ],
    "горнодобыча": [
        "mining", "ore", "diamond", "coal", "potash", "lithium",
        "rare earth", "extraction", "mineral",
    ],
    "золото": [
        "gold", "silver", "precious metal", "bullion", "xau",
        "gold price", "gold demand", "central bank gold",
        "safe haven", "flight to safety",
    ],
    "уголь": [
        "coal", "coking coal", "thermal coal", "coke",
    ],
    "химия": [
        "fertilizer", "ammonia", "nitrogen", "potash", "chemical",
        "urea", "phosphate",
    ],
}

COMMODITY_SECTORS = set(COMMODITY_SECTOR_MAP.keys())

SECTOR_NEWS_MAP: dict[str, list[str]] = {
    "банки": [
        "банковский сектор", "норматив цб", "банковский надзор",
        "капитал банков", "резервы банков", "просроченная задолженность",
        "ипотечное кредитование", "потребительское кредитование",
        "санкции против банков", "swift", "корреспондентские счета",
        "отзыв лицензии банка", "докапитализация банка",
    ],
    "финансы": [
        "фондовый рынок", "мосбиржа санкции", "клиринг санкции",
        "депозитарий санкции", "торги приостановлены", "делистинг",
        "иностранные инвесторы россия", "заморозка активов",
    ],
    "IT": [
        "санкции на экспорт технологий", "запрет поставок микрочипов",
        "экспортный контроль полупроводники", "уход it-компаний",
        "параллельный импорт электроники", "блокировка сервисов россия",
        "отечественное по", "импортозамещение по",
    ],
    "телеком": [
        "санкции на оборудование связи", "5g запрет", "роскомнадзор",
        "блокировка интернет-сервисов", "отключение от сетей",
    ],
    "ритейл": [
        "потребительский спрос", "инфляция продукты", "цены на товары",
        "уход ритейлеров россия", "параллельный импорт товары",
        "продовольственное эмбарго", "запрет на импорт товаров",
    ],
    "e-commerce": [
        "санкции на платежи", "блокировка платёжных систем",
        "трансграничная торговля запрет",
    ],
    "медицина": [
        "запрет на поставки лекарств", "санкции на медоборудование",
        "дефицит лекарств", "локализация производства лекарств",
    ],
    "транспорт": [
        "санкции на авиаперевозки", "запрет полётов", "лизинг самолётов санкции",
        "морские перевозки санкции", "порты санкции", "страхование судов запрет",
    ],
    "девелопмент": [
        "льготная ипотека отмена", "ключевая ставка недвижимость",
        "субсидированная ипотека", "спрос на жильё",
    ],
}

SECTOR_NEWS_SECTORS = set(SECTOR_NEWS_MAP.keys())

MACRO_KEYWORDS = [
    
    "ключевая ставка", "цб рф подняла", "цб рф снизил", "заседание цб",
    "набиуллина", "инфляция в россии", "цб повысил", "цб понизил",
    
    "курс рубля", "рубль ослаб", "рубль укрепил", "доллар превысил",
    
    "новый пакет санкций", "санкции против россии", "минфин сша санкции",
    "запрет на импорт", "нефтяное эмбарго", "swift россия",
    
    "federal reserve", "fed rate", "фрс повысил", "фрс снизил",
    "ecb rate", "interest rate decision",
    
    "военная эскалация", "мобилизация", "военное положение",
    "g7 summit", "g20 summit",
]

# === SECTOR_KEYS с очищенными ключами ===
SECTOR_KEYS = {
    "нефтегаз":    {"нефт", "газ", "газа", "газов", "oil", "gas", "ormuz", "опек", "лукойл", "rosneft", "баррель", "brent", "wti"},
    "металлы":     {"золот", "silver", "металл", "горнодобыча", "gold", "copper", "никел", "сталь"},
    "банки":       {"банк", "сбер", "втб", "цб", "ключевая ставка", "рефинансирование"},
    "финансы":     {"финансы", "фондовый", "moex", "rts", "биржа", "ipo"},
    "энергетика":  {"электроэнергия", "уголь", "угля", "угольн", "энергоноситель", "iea", "генерация"},
    "АПК":         {"агро", "зерно", "удобрение", "сельхоз", "пшеница", "урожай"},
    "IT":          {"айти", "технологии", "software", "софт", "цифровизация", "искусственный интеллект", "it-сектор", "it-компани"},
    "телеком":     {"телеком", "мобильн", "интернет", "роуминг", "оператор связи"},
    "ритейл":      {"ритейл", "retail", "магазин", "розничн", "потребительский"},
    "транспорт":   {"транспорт", "логистика", "перевозк", "жд", "авиа", "морской порт"},
    "девелопмент": {"девелопмент", "строительство", "недвижимость", "жильё", "ипотека"},
    "химия":       {"химия", "химический", "удобрение", "минеральный"},
    "медицина":    {"медицина", "фармацевтика", "здравоохранение", "больница"},
    "e-commerce":   {"e-commerce", "ozon", "wildberries", "маркетплейс", "интернет-торговля"},
    "горнодобыча": {"горнодобыча", "рудник", "рудн", "уголь", "угля", "угольн"},
    "золото":      {"золот", "gold", "драгметалл"},
    "машиностроение": {"машиностроение", "автопром", "автомобиль", "станкостроен"},
    "кибербезопасность": {"кибербезопасность", "кибератак", "хакер", "утечка данных"},
    "лесопромышленность": {"лесопром", "древесин", "целлюлоз", "лесозаготов", "пиломатериал"},
    "валюта":      {"валюта", "доллар", "юань", "евро", "курс рубля"},
}

_TAG_WHOLE_WORD_ONLY = {"газ", "нато"}  # префикс дал бы "газета", "натоптать"

def tag_sectors_by_text(text: str) -> list[str]:
    """Определяет сектора по ключевым словам с точной проверкой границ слов (Word Boundaries)."""
    text_low = text.lower()
    matched = []
    for sector, keywords in SECTOR_KEYS.items():
        for kw in keywords:
            # Короткие слова (<=4 символов): латиница и 1-2 буквы - только целое слово (\b..\b);
            # кириллица 3-4 буквы - с границей слева, но с падежами/производными справа
            # (банк -> банки/банков/Сбербанк не должен быть "не найден", авиа -> авиакомпании).
            if len(kw) <= 4:
                whole = re.fullmatch(r"[a-z0-9]+", kw) or len(kw) <= 2 or kw in _TAG_WHOLE_WORD_ONLY
                pat = r'\b' + re.escape(kw) + (r'\b' if whole else '')
                if re.search(pat, text_low):
                    matched.append(sector)
                    break
            else:
                if kw in text_low:
                    matched.append(sector)
                    break
    return matched

NEWS_MAX_AGE_MINUTES = 120   

NEWS_MAX_AGE_LIQUID_MINUTES = 10
NEWS_CACHE_TTL       = 90    

MILITARY_GEO_STOPWORDS = {
    "харьков", "херсон", "запорожье", "донецк", "луганск", "мариуполь",
    "бахмут", "авдеевка", "купянск", "одесса", "николаев", "киев",
    "украин", "нато", "фронт", "обстрел", "взрыв", "ракетн", "дрон",
    "газораспределительн", "электростанц", "подстанц", "теплоэлектр",
    "военн", "армия ударила", "армия нанесла", "вс рф", "всу",
    "мобилизац", "эвакуац", "беженц", "гуманитарн коридор",
    "изра", "сектор газа", "сектора газа", "ливан", "сирия", "иран", "йемен", "хути",
}

OFFTOPIC_STOPWORDS = {
    "теннис", "футбол", "хоккей", "олимпиад", "чемпионат мира по",
    "sportaran", "sport24", "матч тв", "спортивный обзор",
    "актриса", "певиц", "певец", "концерт", "кинопремьера", "сериал",
    "выступать за сборную", "выступать за", "тренер сборной",
    "погода в", "прогноз погоды", "гороскоп",
}

FACT_PATTERNS: list[tuple[str, str, int, bool]] = [
    
    ("не выплачивать дивиденд",  "отмена дивидендов",      -9,  True),
    ("не выплачивать дивиденды", "отмена дивидендов",      -9,  True),
    ("рекомендовал не выплач",   "отмена дивидендов",      -9,  True),
    ("отказался от дивиденд",    "отмена дивидендов",      -9,  True),
    ("отменил дивиденд",         "отмена дивидендов",      -9,  True),
    ("не будет дивидендов",      "отмена дивидендов",      -9,  True),
    ("дивиденды не рекомендован","отмена дивидендов",      -9,  True),
    ("без дивидендов",           "отмена дивидендов",      -8,  True),
    ("дивиденды не предусмотр",  "отмена дивидендов",      -8,  True),
    
    ("рекомендовал дивиденд",    "рекомендация дивидендов", 9,  True),
    ("рекомендует дивиденд",     "рекомендация дивидендов", 9,  True),
    ("дивиденды за",             "дивиденды объявлены",     8,  True),
    ("дивиденды выше",           "дивиденды выше ожиданий", 10, True),
    
    ("обратный выкуп",           "байбек",                  9,  True),
    ("buyback",                  "байбек",                  9,  True),
    ("байбек",                   "байбек",                  9,  True),
    
    ("рекордная прибыль",        "рекордная прибыль",       8,  True),
    ("прибыль выросла",          "рост прибыли",            7,  True),
    ("выручка выросла",          "рост выручки",            6,  True),
    ("чистая прибыль выросла",   "рост прибыли",            7,  True),
    ("прибыль увеличилась",      "рост прибыли",            6,  True),
    
    ("дополнительная эмиссия",   "допэмиссия",             -10, True),
    ("допэмиссия",               "допэмиссия",             -10, True),
    ("spo",                      "SPO",                    -8,  True),
    
    ("чистый убыток",            "убыток",                 -8,  True),
    ("получил убыток",           "убыток",                 -8,  True),
    ("убыток вырос",             "рост убытка",            -9,  True),
    
    ("новые санкции",            "санкции",                -9,  False),
    ("санкции против",           "санкции",                -9,  False),
    ("попал под санкции",        "санкции",                -10, False),
]

OPINION_PATTERNS = [
    "считает аналитик", "по мнению", "эксперт полагает", "аналитики ожидают",
    "прогноз аналитик", "целевая цена", "рекомендация покупать",
    "обзор рынка", "итоги торгов", "утренний обзор",
]

# 🟢 Срок действия факта в днях по типу события. Раньше ЛЮБАЯ новость,
# включая "допэмиссия"/"отмена дивидендов", выпадала из анализа через
# фиксированные NEWS_MAX_AGE_MINUTES (120 мин, а для ликвидных бумаг -
# всего 10 мин), независимо от важности. Допэмиссия/отмена дивидендов -
# это события, которые реально давят на сентимент бумаги ещё много дней,
# а не 10 минут. Здесь событие само определяет, сколько дней оно ещё
# должно учитываться в анализе (см. _save_ticker_fact/_load_ticker_facts).
EVENT_DURATION_DAYS = {
    "отмена дивидендов":        5,
    "рекомендация дивидендов":  5,
    "дивиденды объявлены":      5,
    "дивиденды выше ожиданий":  5,
    "байбек":                   7,
    "допэмиссия":               7,
    "SPO":                      7,
    "рекордная прибыль":        3,
    "рост прибыли":             3,
    "рост выручки":             3,
    "убыток":                   3,
    "рост убытка":              3,
    "санкции":                  5,
}
EVENT_DURATION_DEFAULT_DAYS = 1  # для событий не из таблицы выше - минимальный запас

def _save_ticker_fact(ticker: str, event: str, weight: int, title: str, desc: str = "") -> None:
    """Сохраняет факт по конкретной компании со сроком действия в Redis -
    чтобы значимое событие (дивиденды/байбек/допэмиссия/санкции) продолжало
    учитываться в анализе дни после того, как сама RSS-новость выпала из
    короткого окна свежести NEWS_MAX_AGE_MINUTES."""
    r = _get_redis()
    if not r or weight == 0:
        return
    days = EVENT_DURATION_DAYS.get(event, EVENT_DURATION_DEFAULT_DAYS)
    try:
        fact = {
            "event": event, "weight": weight, "title": title[:200], "desc": desc[:300],
            "set_at": time.time(), "expires_at": time.time() + days * 86400,
        }
        field = f"{ticker.upper()}:{event}"
        r.hset(RK_TICKER_FACTS, field, json.dumps(fact, ensure_ascii=False))
    except Exception as e:
        logger.warning(f"_save_ticker_fact {ticker}/{event}: {e}")

def _load_ticker_facts(ticker: str) -> list[dict]:
    """Читает ещё активные (не протухшие по expires_at) факты по тикеру.
    Отдаёт список в формате, совместимом с обычными news_items, чтобы
    напрямую подмешиваться в all_facts / промпт для ИИ."""
    r = _get_redis()
    if not r:
        return []
    try:
        raw_map = r.hgetall(RK_TICKER_FACTS)
    except Exception as e:
        logger.warning(f"_load_ticker_facts hgetall: {e}")
        return []

    now = time.time()
    prefix = f"{ticker.upper()}:"
    result = []
    expired_keys = []
    for field, raw in raw_map.items():
        if not field.startswith(prefix):
            continue
        try:
            fact = json.loads(raw)
            if fact.get("expires_at", 0) > now:
                age_min = (now - fact.get("set_at", now)) / 60
                result.append({
                    # 🟢 Раньше "[длится Xд]" склеивался прямо В title
                    # безвозвратно - теперь держим срок отдельным полем, а
                    # исходные title/desc остаются нетронутыми, чтобы
                    # news_display_text() мог сам решить, показывать ли
                    # описание вместо голого хэштег-заголовка.
                    "title": fact["title"], "desc": fact.get("desc", ""),
                    "duration_label": f"[длится {age_min/1440:.1f}д] ",
                    "event": fact["event"], "weight": fact["weight"],
                    "effective_weight": fact["weight"],
                    "is_fact": True, "is_opinion": False, "is_corporate": True,
                    "is_specific": True, "age_min": round(age_min, 0),
                    "source": "sustained_fact",
                })
            else:
                expired_keys.append(field)
        except Exception:
            expired_keys.append(field)

    if expired_keys:
        try:
            r.hdel(RK_TICKER_FACTS, *expired_keys)
        except Exception:
            pass

    return result

def classify_news_item(title: str) -> dict:
    tl = title.lower()
    is_opinion = any(op in tl for op in OPINION_PATTERNS)
    for pattern, event_label, weight, is_corp in FACT_PATTERNS:
        
        if len(pattern) <= 4 and re.fullmatch(r'[a-z0-9]+', pattern):
            if re.search(r'\b' + re.escape(pattern) + r'\b', tl):
                return {"event": event_label, "weight": weight, "is_corporate": is_corp,
                        "is_opinion": False, "is_fact": True}
        elif pattern in tl:
            return {"event": event_label, "weight": weight, "is_corporate": is_corp,
                    "is_opinion": False, "is_fact": True}
    return {"event": "новость", "weight": 0, "is_corporate": False,
            "is_opinion": is_opinion, "is_fact": False}


# --- загрузка RSS: общий кэш, память о мёртвых лентах, терпимый разбор --------------------------
# По логам Railway: (1) одна и та же лента запрашивалась по 5-7 раз за секунду (каждая новость по
# каждому тикеру ходила за всеми лентами заново); (2) mining.com отдавал 403, а RSSHub - 503 для
# smartlabonline/rosbiznessman, и боты бились в них каждый цикл ("источник будет пропускаться" на
# старте не соблюдалось); (3) kitco и bcs-express присылают XML с ошибками, из-за чего вся лента терялась.
_RSS_CACHE_TTL = int(os.getenv("RSS_CACHE_TTL_SEC", "45"))   # было 90: новости ликвидных бумаг живут ~10 минут
_RSS_CACHE: dict[str, tuple[float, list]] = {}
_RSS_INFLIGHT: dict = {}
_RSS_DEAD: dict[str, tuple[float, str]] = {}
_BROWSER_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) "
               "Chrome/124.0.0.0 Safari/537.36")
_XML_BAD_CHARS = re.compile(r"[\x00-\x08\x0b\x0c\x0e-\x1f]")
_BARE_AMP = re.compile(r"&(?!(?:amp|lt|gt|quot|apos|#\d+|#x[0-9a-fA-F]+);)")
_ATOM_NS = "{http://www.w3.org/2005/Atom}"

def _strip_html(text: str) -> str:
    """HTML -> простой текст. Описания Telegram через RSSHub и Google News приходят
    HTML-разметкой (<br>, <a href>), а desc теперь попадает в промпты и сообщения."""
    if not text:
        return ""
    return re.sub(r"\s+", " ", _html.unescape(re.sub(r"<[^>]+>", " ", text))).strip()

NEWS_PROXY = os.getenv("NEWS_PROXY") or None            # например http://user:pass@host:port - для сайтов, которые блокируют IP сервера
NEWS_PROXY_DOMAINS = [d.strip().lower() for d in os.getenv("NEWS_PROXY_DOMAINS", "moex.com,bcs-express.ru,e-disclosure.ru").split(",") if d.strip()]

def _news_proxy_for(url: str) -> str | None:
    if not NEWS_PROXY:
        return None
    host = (url.split("/")[2] if "//" in url else url).lower()
    return NEWS_PROXY if any(host == d or host.endswith("." + d) for d in NEWS_PROXY_DOMAINS) else None

def _why_dead(src: dict) -> str:
    """Настоящая причина, по которой источник не отдал данные (а не общее «нет данных»)."""
    parts = []
    if src.get("kind") == "tg":
        v = _RSS_DEAD.get(f"https://t.me/s/{src.get('channel', '')}")
        if v:
            parts.append(f"t.me/s: {v[1]}")
        v = _RSS_DEAD.get(src["url"])
        if v:
            parts.append(f"RSSHub: {v[1]}")
    else:
        v = _RSS_DEAD.get(src["url"])
        if v:
            parts.append(v[1])
    return "; ".join(parts)[:160] or "лента пустая"

def _rss_mark_dead(url: str, seconds: float, reason: str) -> None:
    prev = _RSS_DEAD.get(url)
    _RSS_DEAD[url] = (time.time() + seconds, reason)
    if not prev or prev[0] <= time.time():   # в лог - один раз, а не на каждый цикл
        logger.warning(f"RSS: {url} пропускается {seconds / 60:.0f} мин - {reason}")

def _sanitize_xml(text: str) -> str:
    """Лечит частые дефекты лент: управляющие символы и неэкранированные '&'
    ('AT&T', '&nbsp;' в XML недопустимы и роняют весь разбор)."""
    return _BARE_AMP.sub("&amp;", _XML_BAD_CHARS.sub("", text))

def _rss_regex_items(text: str, limit: int) -> list[dict]:
    """Запасной разбор, когда XML не читается никак: достаём <item>...</item> регулярками."""
    def tag(block: str, name: str) -> str:
        m = re.search(rf"<{name}\b[^>]*>(.*?)</{name}>", block, re.S | re.I)
        v = m.group(1) if m else ""
        return re.sub(r"^\s*<!\[CDATA\[(.*?)\]\]>\s*$", r"\1", v, flags=re.S)
    items = []
    for m in re.finditer(r"<item\b[^>]*>(.*?)</item>", text, re.S | re.I):
        blk = m.group(1)
        title = _strip_html(tag(blk, "title"))
        if not title:
            continue
        items.append({"title": title, "link": _strip_html(tag(blk, "link")),
                      "pub": _strip_html(tag(blk, "pubDate") or tag(blk, "dc:date")),
                      "desc": _strip_html(tag(blk, "description"))[:300]})
        if len(items) >= limit:
            break
    return items

def _parse_rss_text(text: str, limit: int = 60) -> list[dict]:
    text = text.lstrip("\ufeff \t\r\n")   # BOM/пробел перед <?xml - ParseError
    root = None
    for candidate in (text, None):
        try:
            root = ET.fromstring(candidate if candidate is not None else _sanitize_xml(text))
            break
        except ET.ParseError:
            continue
    if root is None:
        return _rss_regex_items(text, limit)
    items = []
    for item in root.findall(".//item")[:limit]:
        items.append({
            "title": _strip_html(item.findtext("title", "")),
            "link": item.findtext("link", ""),
            "pub": item.findtext("pubDate", ""),
            "desc": _strip_html(item.findtext("description", ""))[:300],
        })
    if not items:  # Atom-ленты: <entry>, дата в <published>/<updated>
        for ent in root.findall(f".//{_ATOM_NS}entry")[:limit]:
            lnk = ent.find(f"{_ATOM_NS}link")
            pub = ent.findtext(f"{_ATOM_NS}published") or ent.findtext(f"{_ATOM_NS}updated") or ""
            try:  # ISO -> RFC 2822, чтобы остальной код разбирал дату единым способом
                pub = datetime.fromisoformat(pub.replace("Z", "+00:00")).strftime("%a, %d %b %Y %H:%M:%S %z")
            except Exception:
                pass
            items.append({
                "title": _strip_html(ent.findtext(f"{_ATOM_NS}title", "")),
                "link": lnk.get("href", "") if lnk is not None else "",
                "pub": pub,
                "desc": _strip_html(ent.findtext(f"{_ATOM_NS}summary", "") or ent.findtext(f"{_ATOM_NS}content", ""))[:300],
            })
    return items

async def _fetch_rss_uncached(session, url: str, headers: dict, timeout: float) -> list[dict]:
    """Один настоящий запрос к ленте. Не бросает исключений: при сбое запоминает ленту как мёртвую."""
    try:
        for attempt in (1, 2):
            hdrs = dict(headers or {})
            if attempt == 2:   # 403 часто значит "бот": пробуем один раз как обычный браузер
                hdrs.update({"User-Agent": _BROWSER_UA, "Accept": "application/rss+xml, application/xml;q=0.9, */*;q=0.8"})
            async with session.get(url, headers=hdrs, timeout=aiohttp.ClientTimeout(total=timeout), proxy=_news_proxy_for(url)) as r:
                if r.status == 403 and attempt == 1:
                    continue
                if r.status != 200:
                    if r.status == 403:
                        _rss_mark_dead(url, 1200, "HTTP 403 (сайт блокирует сервер бота; повтор через 20 мин; можно задать NEWS_PROXY)")
                    elif r.status in (404, 410):
                        _rss_mark_dead(url, 21600, f"HTTP {r.status} (лента не найдена, адрес мог измениться; повтор через 6 ч)")
                    else:   # 429/5xx (в т.ч. 503 у RSSHub для каналов без web-превью): отдохнуть и повторить
                        _rss_mark_dead(url, 600, f"HTTP {r.status} (повтор через 10 мин)")
                    return []
                text = await r.text(errors="replace")
                break
        items = _parse_rss_text(text, 60)
        if not items and "<item" not in text.lower() and "<entry" not in text.lower():
            _rss_mark_dead(url, 1200, "ответ не похож на RSS (страница-заглушка/защита от ботов?)")
        if "/telegram/channel/" in url:
            logger.debug(f"Telegram RSSHub OK: {url.split('/')[-1].split('?')[0]} ({len(items)} новостей)")
        return items
    except Exception as e:
        _rss_mark_dead(url, 300, f"ошибка запроса: {type(e).__name__} {str(e)[:100]}".strip())
        return []

async def _fetch_rss(session: aiohttp.ClientSession, url: str, headers: dict,
                     limit: int = 20, timeout: float = 8) -> list[dict]:
    now = time.time()
    dead = _RSS_DEAD.get(url)
    if dead and dead[0] > now:
        return []
    cached = _RSS_CACHE.get(url)
    if cached and now - cached[0] < _RSS_CACHE_TTL:
        return cached[1][:limit]
    pending = _RSS_INFLIGHT.get(url)
    if pending is not None:   # тот же запрос уже идёт (старт: сотни тикеров ждут одни и те же ленты)
        try:
            return (await asyncio.shield(pending))[:limit]
        except Exception:
            return []
    fut = asyncio.get_running_loop().create_future()
    _RSS_INFLIGHT[url] = fut
    items: list[dict] = []
    try:
        items = await _fetch_rss_uncached(session, url, headers, timeout)
        if items:
            _RSS_CACHE[url] = (time.time(), items)
    finally:
        _RSS_INFLIGHT.pop(url, None)
        if not fut.done():
            fut.set_result(items)
    return items[:limit]

def _word_match(word: str, text: str) -> bool:
    """Word-boundary матч для тикеров и коротких слов."""
    if not word:
        return False
    return bool(re.search(r'\b' + re.escape(word.lower()) + r'\b', text.lower()))

def _marker_match(marker: str, text: str) -> bool:
    """
    Умный матч маркеров компании:
    - Спецсимволы (эн+, en+) - substring
    - Короткие <=5 символов - word-boundary + защита от дефисных слов (мтс-банк)
    - Длинные - stem-матч для учёта падежей (мосбиржи → мосбирж)
    """
    if not marker:
        return False
    marker_l = marker.lower()
    text_l   = text.lower()

    if re.search(r'[+\-\.]', marker_l):
        return marker_l in text_l

    if len(marker_l) <= 5:
        if not re.search(r'\b' + re.escape(marker_l) + r'\b', text_l):
            return False
        idx = text_l.find(marker_l)
        while idx != -1:
            end = idx + len(marker_l)
            if end < len(text_l) and text_l[end] == '-':
                idx = text_l.find(marker_l, end)
                continue
            return True
        return False
    else:
        stem = marker_l[:-2] if len(marker_l) > 5 else marker_l
        return stem in text_l

from difflib import SequenceMatcher

def _dedup_news_items(raw: list[dict], threshold: float = None) -> list[dict]:
    """
    Дедупликация новостей по смысловой похожести заголовков (SequenceMatcher),
    а не по точному совпадению первых N символов.

    Раньше два заголовка про одно и то же событие, но с разной первой фразой
    ("Совет директоров рекомендовал дивиденды..." vs "Стало известно, что
    рекомендованы дивиденды...") считались РАЗНЫМИ новостями, потому что не
    совпадали префиксом - обе попадали в анализ как два независимых факта,
    задваивая вес события и дублируя контекст в промпте для ИИ.

    Сравниваем каждую новость (от свежих к старым) с уже принятыми - если
    похожесть заголовков выше порога (по умолчанию берётся из настройки
    news_dedup_similarity, 0-100%), считаем дублем и оставляем только более
    свежую версию.
    """
    if not raw:
        return []
    if threshold is None:
        threshold = get_bot_settings()["news_dedup_similarity"] / 100.0

    raw_sorted = sorted(raw, key=lambda x: x.get("age_min", 999))
    unique: list[dict] = []
    seen_norms: list[str] = []
    for it in raw_sorted:
        norm = re.sub(r'[^\w\s]', '', it.get("title", "").lower()).strip()
        if not norm:
            continue
        if any(SequenceMatcher(None, norm, prev).ratio() >= threshold for prev in seen_norms):
            continue
        unique.append(it)
        seen_norms.append(norm)
    return unique

def _search_word_in_text(word: str, text_lower: str) -> bool:
    """Поиск слова для фильтра новостей. Короткие латинские токены (т, it, head,
    posi, ...) раньше искались как ПОДСТРОКА и ловили любой английский заголовок
    ('t' в 'market', 'it' в 'bitcoin') - для них требуем границы слова.
    Кириллические и длинные слова оставляем подстрокой (падежные формы:
    нефть/нефти, газ/газа)."""
    if not word:
        return False
    w = word.lower()
    if len(w) <= 4 and re.fullmatch(r"[a-z0-9]+", w):
        return bool(re.search(r"(?<![a-z0-9])" + re.escape(w) + r"(?![a-z0-9])", text_lower))
    return w in text_lower

import re as _re
# ═══════════════════════════════════════════════════════════════════════════
# НОВОСТНОЙ ДВИЖОК v2 (v38)
#
# Зачем: прежний слой искал подстроки в заголовке по каждому тикеру отдельно, и в ИИ попадала «бурда»:
#  - «Газпром нефть»/«Газпромбанк» приписывались GAZP, «Магнитогорск» - Магниту, «пик инфляции» - ПИК;
#  - «не рекомендовал дивиденды» получал +9 (совпадало «рекомендовал дивиденд»);
#  - пересказ движения цены («акции X выросли») принимался за причину роста;
#  - рекламные посты и обзоры рынка считались новостями;
#  - нераспознанная дата = «новость только что»; дедуп оставлял САМУЮ СВЕЖУЮ копию, и время публикации терялось.
#
# Теперь: каждая запись разбирается ОДИН раз -> дедуп/кластер по смыслу (время = самое раннее) ->
# привязка к компании по самому длинному совпадению -> тип контента (реклама/обзор/движение цены/слух/мнение) ->
# событие со стадией и учётом отрицаний -> (опц.) проверка ИИ со строгой схемой и цитатой-доказательством ->
# вес = событие x стадия x достоверность x подтверждение x новизна. fetch_russian_news() отдаёт те же поля,
# что раньше (плюс новые), поэтому остальной код бота не меняется. Откат: настройка news_engine_v2 = 0.
# ═══════════════════════════════════════════════════════════════════════════
import hashlib as _hashlib
import html as _htmlmod
from email.utils import parsedate_to_datetime as _parsedate

# ───────── реестр источников ─────────
# (tier, надёжность 0..1, тип). tier 1 - первоисточник/агентство, 2 - СМИ, 3 - Telegram/блоги/агрегаторы.
_SRC_META = {
    "www.cbr.ru": (1, 1.00, "official"), "cbr.ru": (1, 1.00, "official"),
    "www.moex.com": (1, 0.95, "official"),
    "www.interfax.ru": (1, 0.90, "wire"), "tass.ru": (1, 0.90, "wire"), "1prime.ru": (1, 0.85, "wire"),
    "www.kommersant.ru": (2, 0.85, "media"), "www.vedomosti.ru": (2, 0.85, "media"),
    "rssexport.rbc.ru": (2, 0.80, "media"), "www.finam.ru": (2, 0.60, "analytics"),
    "bcs-express.ru": (2, 0.60, "analytics"),
    "smart-lab.ru": (3, 0.35, "blog"),            # лента - посты пользователей: шум, мнения
    "tg:interfaxonline": (1, 0.85, "wire"), "tg:bbbreaking": (2, 0.70, "breaking"), "tg:banksta": (2, 0.65, "media"),
    "tg:markettwits": (3, 0.55, "mixed"), "tg:russianmacro": (3, 0.55, "mixed"), "tg:rosbiznessman": (3, 0.50, "mixed"),
    "tg:moexpert": (3, 0.50, "mixed"), "tg:smartlabonline": (3, 0.45, "mixed"), "tg:selfinvestor": (3, 0.45, "mixed"),
    "tg:aleteyanews": (2, 0.75, "media"),        # ретрансляция раскрытий e-disclosure (по описанию владельца бота)
}
# Банк России: официальные RSS (cbr.ru/development/RSS). Решения по ставке и пресс-релизы - первоисточник.
NEWS_EXTRA_RSS = [
    "https://www.cbr.ru/rss/eventrss",     # новости, интервью, выступления
    "https://www.cbr.ru/rss/RssPress",     # пресс-релизы
]

def _src_id_of(url: str) -> str:
    if "/telegram/channel/" in url:
        return "tg:" + url.rsplit("/", 1)[-1].split("?")[0].lower()
    parts = url.split("/")
    return parts[2] if len(parts) > 2 else url

def _src_meta_env() -> dict:
    """NEWS_SRC_META="tg:aleteyanews=2:0.75:media;www.e-disclosure.ru=1:0.95:official" -> {id: (tier, надёжность, тип)}"""
    out = {}
    for part in os.getenv("NEWS_SRC_META", "").split(";"):
        if "=" not in part:
            continue
        sid, val = part.split("=", 1)
        f = val.strip().split(":")
        try:
            out[sid.strip().lower()] = (int(f[0]), max(0.0, min(1.0, float(f[1]))), f[2].strip() if len(f) > 2 else "unknown")
        except Exception:
            continue
    return out

_SRC_META_ENV = _src_meta_env()

def src_meta(src_id: str) -> tuple[int, float, str]:
    return _SRC_META_ENV.get(src_id) or _SRC_META.get(src_id, (3, 0.50, "unknown"))

def news_sources() -> list[dict]:
    """Все источники: существующие RUSSIAN_NEWS_RSS + официальные + из env (NEWS_EXTRA_RSS / NEWS_TG_CHANNELS)."""
    seen, out = set(), []
    disabled = {x.strip().lower() for x in os.getenv("NEWS_DISABLE", "").split(",") if x.strip()}   # v49: NEWS_DISABLE=bcs-express.ru,tg:xxx
    urls = list(RUSSIAN_NEWS_RSS) + NEWS_EXTRA_RSS
    urls += [u.strip() for u in os.getenv("NEWS_EXTRA_RSS", "").split(",") if u.strip()]
    urls += [_tg(c.strip()) for c in os.getenv("NEWS_TG_CHANNELS", "").split(",") if c.strip()]
    for u in urls:
        sid = _src_id_of(u)
        if sid in seen or sid.lower() in disabled:
            continue
        seen.add(sid)
        tier, rel, typ = src_meta(sid)
        out.append({"id": sid, "url": u, "kind": "tg" if sid.startswith("tg:") else "rss", "tier": tier, "rel": rel, "type": typ,
                    "channel": sid[3:] if sid.startswith("tg:") else ""})
    return out

# ───────── здоровье источников ─────────
_news_health: dict = {}

def _health_ok(sid: str, n_items: int, newest_ts: float | None) -> None:
    h = _news_health.setdefault(sid, {"ok": 0.0, "fail": 0, "last_item_ts": 0.0, "n": 0, "err": ""})
    h["ok"], h["fail"], h["n"], h["err"] = time.time(), 0, n_items, ""
    if newest_ts:
        h["last_item_ts"] = max(h["last_item_ts"], newest_ts)

def _health_fail(sid: str, err: str) -> None:
    h = _news_health.setdefault(sid, {"ok": 0.0, "fail": 0, "last_item_ts": 0.0, "n": 0, "err": ""})
    h["fail"] += 1
    h["err"] = err[:80]

# ───────── даты ─────────
_first_seen: dict = {}          # item_id -> epoch первого появления у нас
_FUTURE_TOLERANCE = 300         # дата из будущего больше чем на 5 мин - ошибка ленты
_MAX_AGE_SEC = 72 * 3600

def parse_pub(pub) -> float | None:
    """RFC 2822 / ISO 8601 / datetime -> epoch UTC. Без часового пояса считаем UTC. None - не разобрали."""
    if pub is None or pub == "":
        return None
    try:
        if isinstance(pub, datetime):
            d = pub
        else:
            s = str(pub).strip()
            try:
                d = _parsedate(s)
            except Exception:
                d = datetime.fromisoformat(s.replace("Z", "+00:00"))
        if d.tzinfo is None:
            d = d.replace(tzinfo=timezone.utc)
        return d.timestamp()
    except Exception:
        return None

def resolve_event_ts(pub_ts: float | None, item_id: str, now: float) -> tuple[float, bool]:
    """(время события, дата_надёжна). Дата из ленты принимается, если она не из будущего и не старше 72 ч;
    иначе берём момент первого появления у нас - но НИКОГДА не «0 минут назад» на каждом цикле."""
    fs = _first_seen.setdefault(item_id, now)
    if pub_ts is not None and pub_ts <= now + _FUTURE_TOLERANCE and now - pub_ts <= _MAX_AGE_SEC:
        return min(pub_ts, now), True
    return fs, False

# ───────── Telegram напрямую (t.me/s/<канал>) ─────────
# Публичные каналы отдают веб-превью с точным временем публикации. Не зависит от RSSHub (публичный
# rsshub.app часто режет Telegram 503/403). RSSHub остаётся запасным путём.
_TG_CACHE: dict = {}
_TG_BLOCK = _re.compile(r'data-post="([^"]+)"(.*?)(?=data-post="|\Z)', _re.S)
_TG_TEXT = _re.compile(r'<div class="tgme_widget_message_text[^"]*"[^>]*>(.*?)</div>', _re.S)
_TG_TIME = _re.compile(r'<time[^>]*datetime="([^"]+)"')
_LEAD_JUNK = _re.compile(r"^[\W_]+", _re.U)

def parse_tg_web(html_text: str, limit: int = 30) -> list[dict]:
    items = []
    for m in _TG_BLOCK.finditer(html_text or ""):
        post, body = m.group(1), m.group(2)
        tm, tt = _TG_TIME.search(body), _TG_TEXT.search(body)
        if not tt:
            continue                               # фото/репост без текста
        raw = _re.sub(r"<br\s*/?>", "\n", tt.group(1))
        text = _htmlmod.unescape(_re.sub(r"<[^>]+>", "", raw)).strip()
        lines = [ln.strip() for ln in text.split("\n") if ln.strip()]
        if not lines:
            continue
        title = _LEAD_JUNK.sub("", lines[0])[:220] or lines[0][:220]
        desc = " ".join(lines[1:])[:400] if len(lines) > 1 else ""
        items.append({"title": title, "desc": desc, "link": f"https://t.me/{post}",
                      "pub": tm.group(1) if tm else "", "uid": post})
    return items[-limit:][::-1]                    # свежие первыми

async def _fetch_tg_web(channel: str) -> list[dict] | None:
    now = time.time()
    c = _TG_CACHE.get(channel)
    if c and now - c[0] < max(30, _RSS_CACHE_TTL):
        return c[1]
    url = f"https://t.me/s/{channel}"
    dead = _RSS_DEAD.get(url)
    if dead and dead[0] > now:
        return None
    try:
        async with _get_http_session().get(url, headers={"User-Agent": _BROWSER_UA, "Accept-Language": "ru,en;q=0.8"},
                                           timeout=aiohttp.ClientTimeout(total=8)) as r:
            if r.status != 200:
                _rss_mark_dead(url, 600 if r.status >= 500 or r.status == 429 else 3600, f"HTTP {r.status}")
                return None
            html_text = await r.text(errors="replace")
        items = parse_tg_web(html_text)
        if not items:                                   # канал без веб-превью / страница-заглушка
            _rss_mark_dead(url, 3600, "нет сообщений в t.me/s (веб-превью выключено?)")
            return None
        _TG_CACHE[channel] = (now, items)
        return items
    except Exception as e:
        _rss_mark_dead(url, 300, f"ошибка: {str(e)[:80]}")
        return None

async def fetch_source_items(src: dict) -> list[dict]:
    """Сырые записи источника. Для Telegram: сначала t.me/s, затем RSSHub."""
    if src["kind"] == "tg":
        items = await _fetch_tg_web(src["channel"])
        if items:
            return items
    return await _fetch_rss(_get_http_session(), src["url"], {"User-Agent": "Mozilla/5.0 (compatible; MOEXBot/1.0)"}, limit=40)


# ───────── привязка новости к компании ─────────
# Принцип: все варианты названий ищутся по тексту, самое ДЛИННОЕ совпадение «занимает» участок, остальные
# внутри него не считаются. «Газпром нефть» занимает участок целиком и не даёт совпадения «Газпром»;
# падежи - явными окончаниями (Магнита/Магниту, но не «магнитные»); двусмысленные имена (Лента, ПИК,
# Самолёт, Магнит, Полюс...) принимаются только с контекстом компании.
_PERSON_ALIASES = {"греф", "миллер", "сечин", "костин", "алекперов", "мордашов", "потанин", "мельниченко", "вексельберг"}
_AMBIGUOUS_ALIASES = {"лента", "пик", "самолёт", "самолет", "магнит", "полюс", "позитив", "астра", "циан", "сургут", "мечел"}
_DROP_ALIASES = {"t", "five", "head", "tcs"}       # однобуквенные/английские слова: дают мусор, остаются тикеры ЗАГЛАВНЫМИ и полные названия
_COMPOUND_RELATED = [   # (regex, родительский тикер) - дочерние/связанные структуры: не «новость про компанию»
    (r"газпром[\s\-]?нефт\w*", "GAZP"), (r"газпромбанк\w*", "GAZP"), (r"газпром[\s\-]+межрегионгаз\w*", "GAZP"),
    (r"газпром[\s\-]+энергохолдинг\w*", "GAZP"), (r"газпром[\s\-]+капитал\w*", "GAZP"), (r"газпром[\s\-]+экспорт\w*", "GAZP"),
    (r"газпром[\s\-]+трансгаз\w*", "GAZP"), (r"газпром[\s\-]+добыч\w*", "GAZP"), (r"газпром[\s\-]+бурени\w*", "GAZP"),
    (r"роснефтегаз\w*", "ROSN"), (r"мтс[\s\-]+банк\w*", "MTSS"),
]
_COMPOUND_IGNORE = [   # не компании
    r"индекс\w*\s+(?:мосбирж\w*|московск\w+\s+бирж\w*)", r"imoex|mcftr|moexbc|rtsi", r"lenta\.ru|лента\.ру",
    r"индекс\w*\s+rts|индекс\s+ртс",
]
_CO_CTX = _re.compile(
    r"(?:акци[ийяюе]|бумаг\w*|тикер|компани\w*|групп\w*|холдинг\w*|эмитент\w*|выручк\w*|прибыл\w*|дивиденд\w*|совет\w*\s+директор\w*|"
    r"мсфо|рсбу|ритейлер\w*|торгов\w+\s+сет\w*|сеть|сети|застройщик\w*|девелопер\w*|\bао\b|\bпао\b|капитализац\w*|отчётност\w*|отчетност\w*|"
    r"байбек\w*|допэмисси\w*|облигаци\w*|\bipo\b|\bspo\b|гендиректор\w*|генеральн\w+\s+директор\w*|топ-менеджер\w*|квартал\w*|"
    r"маркетплейс\w*|супермаркет\w*|гипермаркет\w*|рекомендовал\w*|буст|бизнес|месторожден\w*|золот\w*|добыч\w*|нефт\w*)")

def _decl_regex(alias: str) -> str:
    a = alias.lower().strip()
    parts = _re.split(r"[\s\-]+", a)
    last = parts[-1]
    if not _re.fullmatch(r"[а-яё]+", last):
        body = _re.escape(last)
    else:
        if last.endswith(("а", "я")):   body = _re.escape(last[:-1]) + r"(?:а|я|ы|и|е|у|ю|ой|ей|ою|ею)"
        elif last.endswith("ь"):        body = _re.escape(last[:-1]) + r"(?:ь|я|ю|е|ем|и|ей|ям)"
        elif last.endswith("й"):        body = _re.escape(last[:-1]) + r"(?:й|я|ю|е|ем|и|ев|ям)"
        elif last.endswith(("о", "е")): body = _re.escape(last[:-1]) + r"(?:о|е|а|у|ом|ы|ов|и)"
        else:                           body = _re.escape(last) + r"(?:а|у|ом|е|ы|ов|ам|ами|ах|ем|ём|и|я|ю)?"
    pre = r"[\s\-]+".join([_re.escape(p) for p in parts[:-1]] + [body])
    return r"(?<![а-яёa-z0-9])" + pre + r"(?![а-яёa-z0-9])"

_alias_index: dict = {}

def _build_alias_index() -> dict:
    ent, sym = [], {}
    for tk, entry in MOEX_STOCKS.items():
        name = entry[1]
        markers = set(entry[3]) if len(entry) > 3 and entry[3] else set()
        base = _re.sub(r"\s+п\.$", "", name).strip()
        group = base.lower()
        aliases = {m.lower() for m in markers} | {base.lower()}
        for al in aliases:
            if len(al) < 2 or al in _DROP_ALIASES:
                continue
            ent.append({"rx": _re.compile(_decl_regex(al)), "ticker": tk, "alias": al, "group": group,
                        "person": al in _PERSON_ALIASES, "ambiguous": al in _AMBIGUOUS_ALIASES, "len": len(al), "kind": "name"})
        if len(tk) >= 3:
            sym[tk] = group
    for rx, parent in _COMPOUND_RELATED:
        ent.append({"rx": _re.compile(r"(?<![а-яёa-z0-9])" + rx + r"(?![а-яёa-z0-9])"), "ticker": parent, "alias": rx, "group": MOEX_STOCKS.get(parent, ("", parent))[1].lower(),
                    "person": False, "ambiguous": False, "len": 99, "kind": "related"})
    for rx in _COMPOUND_IGNORE:
        ent.append({"rx": _re.compile(rx), "ticker": None, "alias": rx, "group": "", "person": False, "ambiguous": False, "len": 100, "kind": "ignore"})
    ent.sort(key=lambda e: -e["len"])
    sym_rx = _re.compile(r"(?<![A-Za-z0-9])(" + "|".join(_re.escape(t) for t in sorted(sym, key=len, reverse=True)) + r")(?![A-Za-z0-9])") if sym else None
    return {"entries": ent, "sym_rx": sym_rx, "sym": sym, "n": len(MOEX_STOCKS)}

def _idx() -> dict:
    global _alias_index
    if not _alias_index or _alias_index.get("n") != len(MOEX_STOCKS):
        _alias_index = _build_alias_index()
    return _alias_index

def _overlaps(span, claimed) -> bool:
    return any(not (span[1] <= c[0] or span[0] >= c[1]) for c in claimed)

def _scan_text(text: str) -> list[dict]:
    idx = _idx()
    low, claimed, found = text.lower(), [], []
    for e in idx["entries"]:
        for m in e["rx"].finditer(low):
            sp = m.span()
            if _overlaps(sp, claimed):
                continue
            claimed.append(sp)
            if e["kind"] == "ignore":
                continue
            if e["ambiguous"]:
                seg = text[sp[0]:sp[1]]
                ctx = low[max(0, sp[0] - 60): sp[1] + 60]
                quoted = sp[0] > 0 and text[sp[0] - 1] in "«\"“'"
                capital = seg[:1].isupper() or seg.isupper()
                if not (capital and (quoted or _CO_CTX.search(ctx))):
                    continue
            found.append({"ticker": e["ticker"], "alias": e["alias"], "group": e["group"], "person": e["person"],
                          "kind": e["kind"], "span": sp})
    sr = idx["sym_rx"]
    if sr:
        for m in sr.finditer(text):
            tk = m.group(1)
            if _overlaps(m.span(), claimed):
                continue
            if tk == "MOEX":     # «индекс MOEX» - индекс, а не акции биржи
                pre = text[max(0, m.start() - 16): m.start()].lower()
                if "акци" not in pre and "бумаг" not in pre:
                    continue
            found.append({"ticker": tk, "alias": tk, "group": idx["sym"][tk], "person": False, "kind": "name", "span": m.span()})
    return found

def link_entities(title: str, desc: str = "") -> dict:
    """{'tickers': {TICKER: роль}, 'groups': число разных компаний в заголовке}
    роли: subject (в заголовке), mention (только в тексте), person (упомянут руководитель), related (дочерняя структура)."""
    out: dict = {}
    t_groups = set()
    for e in _scan_text(title):
        tk = e["ticker"]
        if e["kind"] == "related":
            role = "related"
        elif e["person"]:
            role = "person"
        else:
            role = "subject"
            t_groups.add(e["group"])
        if _ROLE_RANK.get(role, 0) > _ROLE_RANK.get(out.get(tk), 0):
            out[tk] = role
    for e in _scan_text(desc[:300]):
        tk = e["ticker"]
        if tk in out:
            continue
        out[tk] = "related" if e["kind"] == "related" else ("person" if e["person"] else "mention")
    return {"tickers": out, "groups": len(t_groups)}

_ROLE_RANK = {None: 0, "mention": 1, "person": 2, "related": 3, "subject": 4}


# ───────── тип контента и событие ─────────
def _nz(s: str) -> str:
    return _re.sub(r"\s+", " ", (s or "").lower().replace("ё", "е")).strip()

_AD_RX = _re.compile(r"#реклама|\bреклама\b|\berid\b|промокод|подписывайтесь|подпишись|подпишитесь|подписаться\s+на\s+(?:наш|канал)|присоединя\w+\s+к\s+нам|розыгрыш|бесплатн\w+\s+(?:вебинар|курс|урок)|"
                     r"откро\w+\s+брокерск|партнер\w+\s+материал|на\s+правах\s+рекламы|скидк\w+\s+(?:до\s+)?\d+\s*%|переходи\w*\s+по\s+ссылк|жми\w*\s+на\s+ссылк")
_WRAP_RX = _re.compile(r"итоги\s+торгов|обзор\s+рынка|рынок\s+акций\s+(?:рф|росси\w+)|индекс\w*\s+(?:мосбирж\w*|московск\w+\s+бирж\w*|rts|ртс)\s+(?:\w+\s+){0,3}"
                       r"(?:вырос\w*|упал\w*|снизи\w+|завершил\w*|закрыл\w*|опусти\w+|подня\w+|прибавил\w*|потерял\w*|отскочил\w*)|"
                       r"\bтоп-?\d+\b|лидеры\s+(?:роста|падения)|(?:утренний|вечерний|дневной)\s+обзор|главное\s+за\s+(?:день|неделю)|дайджест|"
                       r"что\s+происходит\s+на\s+рынке|за\s+неделю\b|подборка|повестка\s+дня|календарь\s+(?:событий|инвестора)|"
                       r"\bфьючерс\w*\s+на\s+индекс|рынок\s+открылся|рынок\s+закрылся|торги\s+(?:на\s+мосбирже\s+)?(?:открыл|заверш|закрыл)")
_PRICE_VERBS = (r"(?:вырос\w*|выросл\w*|упал\w*|упали|подорожал\w*|подешевел\w*|растут|растет|рост\w*|снижа\w+|снижени\w+|обвалил\w*|обвал\w*|"
                r"взлетел\w*|взлет\w*|подскочил\w*|просел\w*|просад\w+|дорожа\w+|дешеве\w+|лидир\w+|отскочил\w*|скорректир\w+|"
                r"торгуются\s+в\s+(?:плюсе|минусе)|в\s+плюсе|в\s+минусе)")
_PRICE_RX = _re.compile(r"(?:акци\w+|бумаг\w+|котировк\w+|капитализаци\w+|курс\w*\s+акци\w+|расписки)\s+(?:\w+\s+){0,3}" + _PRICE_VERBS +
                        r"|^\W*[a-z]{3,5}\s*[+\-−]\s*\d+[.,]?\d*\s*%|[+\-−]\s*\d+[.,]?\d*\s*%\s+(?:по|за)\s+(?:итогам|день|сесси)")
_PRICE_UP = _re.compile(r"вырос|выросл|подорожал|растут|растет|взлетел|подскочил|отскочил|в плюсе|\+\s*\d")
_RUMOR_RX = _re.compile(r"(?:^|\s)источни\w+\s*[:—–-]|по\s+данным\s+(?:источник|инсайдер)|источник\w*\s+(?:сообщ|рассказ|утвержд|знакомы)|\bслух\w*|инсайд\w*|\bякобы\b|не\s+подтвержд\w*|"
                        r"предположительно|по\s+информации\s+(?:сми|издани|источник)|по\s+неофициальн\w+")
_OPINION_RX = _re.compile(r"аналитик\w*|эксперт\w*|по\s+мнению|\bсчита\w+|прогноз\w*\s+(?:аналитик|эксперт)|ожида\w+\s+(?:аналитик|эксперт)|"
                          r"рекомендаци\w+\s+(?:покупать|продавать|держать)|целев\w+\s+цен|обзор\b|мнение")
_PLAN_RX = _re.compile(r"\b(?:может|могут|планиру\w+|собира\w+|намерен\w*|рассмотр\w+|ожидает\w*|рассматрива\w+)\b")
_PROPOSAL_RX = _re.compile(r"\b(?:предложи\w+|предлагает|предложат|предлагают)\b")
_BELOW_EXP = _re.compile(r"ниже\s+ожидани|хуже\s+ожидани|слабее\s+ожидани|не\s+оправда\w+\s+ожидани|ниже\s+прогноз")
_ABOVE_EXP = _re.compile(r"выше\s+ожидани|лучше\s+ожидани|сильнее\s+ожидани|превысил\w*\s+ожидани|выше\s+прогноз")
_W = r"(?:\w+\s+){0,3}"

# (id, regex, событие, вес, стадия)  - порядок важен: отрицательные и специфичные варианты СТОЯТ РАНЬШЕ общих
_EVENT_RULES_RAW = [
    ("div_cancel", r"не\s+(?:будет|станет|намерен\w*|планиру\w+|собира\w+)\s+(?:выплачивать|платить)\s+дивиденд|не\s+рекомендова\w+\s+(?:\w+\s+){0,3}дивиденд|"
                   r"рекомендова\w+\s+не\s+(?:выплачивать|платить)|отказ\w*\s+(?:от\s+)?(?:выплат\w*\s+)?дивиденд|отмени\w+\s+дивиденд|\bбез\s+дивиденд|"
                   r"дивиденд\w*\s+(?:за\s+\S+\s+)?не\s+(?:рекомендован|предусмотрен|будут\s+выплач|выплач)|(?:решил\w*|решение)\s+не\s+(?:выплачивать|платить)\s+дивиденд|"
                   r"пропуст\w+\s+дивиденд|не\s+выплат\w+\s+дивиденд|дивиденд\w*\s+(?:\w+\s+){0,2}отмен\w+", "отмена дивидендов", -9, "decision"),
    ("div_cut", r"(?:снизи\w+|сократи\w+|урезал\w*|уменьши\w+)\s+" + _W + r"дивиденд|дивиденд\w*\s+(?:\w+\s+){0,4}(?:снизят\w*|сократят\w*|ниже\s+ожидани|ниже\s+прошл)",
                "дивиденды ниже ожиданий", -7, "decision"),
    ("div_above", r"дивиденд\w*\s+(?:\w+\s+){0,4}(?:выше\s+ожидани|превыс\w+\s+ожидани)|рекордн\w+\s+дивиденд|дивиденд\w*\s+" + _W + r"рекорд",
                  "дивиденды выше ожиданий", 10, "decision"),
    ("div_raise", r"(?:повыси\w+|увеличи\w+|нарасти\w+)\s+" + _W + r"дивиденд|дивиденд\w*\s+" + _W + r"(?:вырос\w*|увеличат\w*|повысят\w*)",
                  "рост дивидендов", 7, "decision"),
    ("div_recommend", r"(?:рекомендова\w+|рекомендует|рекомендуют)\s+" + _W + r"дивиденд", "рекомендация дивидендов", 8, "recommendation"),
    ("div_approved", r"(?:утверди\w+|одобри\w+)\s+" + _W + r"дивиденд|дивиденд\w*\s+(?:\w+\s+){0,2}(?:утвержден\w+|одобрен\w+)", "дивиденды утверждены", 5, "decision"),
    ("div_announce", r"(?:объяви\w+|выплат\w+|направ\w+)\s+" + _W + r"дивиденд|дивиденд\w*\s+(?:составят|составили|составит)", "дивиденды объявлены", 6, "decision"),
    ("div_plan", r"(?:рассмотр\w+|обсуд\w+|определ\w+)\s+(?:вопрос\w*\s+)?(?:о\s+)?(?:выплат\w+\s+)?дивиденд", "дивиденды: заседание", 1, "plan"),
    ("bb_cancel", r"отказ\w*\s+от\s+(?:\w+\s+){0,2}(?:обратного\s+выкупа|байбек)|приостанови\w+\s+(?:\w+\s+){0,2}(?:обратного\s+выкупа|байбек)|не\s+будет\s+(?:выкупать|проводить\s+байбек)|(?:байбек\w*|обратн\w+\s+выкуп\w*)\s+(?:\w+\s+){0,2}(?:отмен\w+|приостановл\w+)",
                  "отмена байбека", -5, "decision"),
    ("bb_start", r"(?:объяви\w+|запусти\w+|одобри\w+|утверди\w+|возобнови\w+|продли\w+|начал\w+)\s+" + _W + r"(?:обратн\w+\s+выкуп|байбек|buyback)|"
                 r"(?:обратн\w+\s+выкуп|байбек|buyback)\s+(?:на\s+\d|объем\w*|в\s+размере)", "байбек", 8, "decision"),
    ("bb_plan", r"(?:рассмотр\w+|планиру\w+|может\s+запустить)\s+" + _W + r"(?:обратн\w+\s+выкуп|байбек)", "байбек: план", 3, "plan"),
    ("loss_shrink", r"убыт\w+\s+" + _W + r"(?:сократи\w+|снизи\w+|уменьши\w+)", "сокращение убытка", 3, "decision"),
    ("loss", r"чист\w+\s+убыт\w+|получи\w+\s+убыт\w+|убыт\w+\s+(?:составил|вырос|по\s+(?:мсфо|рсбу))|ушл\w+\s+в\s+минус|вышл\w+\s+в\s+убыток", "убыток", -8, "decision"),
    ("profit_rec", r"рекордн\w+\s+(?:чист\w+\s+)?прибыл", "рекордная прибыль", 8, "decision"),
    ("profit_up", r"прибыл\w+\s+(?:\w+\s+){0,4}(?:вырос\w*|увеличи\w+|подскочи\w+|удвои\w+|утрои\w+|выше\s+ожидани)|(?:увеличи\w+|нарасти\w+|нарастил\w*|повыси\w+)\s+(?:\w+\s+){0,3}прибыл", "рост прибыли", 7, "decision"),
    ("profit_down", r"прибыл\w+\s+(?:\w+\s+){0,4}(?:снизи\w+|сократи\w+|упал\w*|уменьши\w+|просел\w*|ниже\s+ожидани)|(?:снизи\w+|сократи\w+|уменьши\w+)\s+(?:\w+\s+){0,3}прибыл", "снижение прибыли", -7, "decision"),
    ("rev_up", r"выручк\w+\s+(?:\w+\s+){0,4}(?:вырос\w*|увеличи\w+|подскочи\w+|выше\s+ожидани)|(?:увеличи\w+|нарасти\w+|нарастил\w*|повыси\w+)\s+(?:\w+\s+){0,3}выручк", "рост выручки", 5, "decision"),
    ("rev_down", r"выручк\w+\s+(?:\w+\s+){0,4}(?:снизи\w+|сократи\w+|упал\w*|уменьши\w+|ниже\s+ожидани)|(?:снизи\w+|сократи\w+|уменьши\w+)\s+(?:\w+\s+){0,3}выручк", "снижение выручки", -5, "decision"),
    ("guide_up", r"(?:повыси\w+|улучши\w+)\s+" + r"(?:\w+\s+){0,2}(?:прогноз|гайденс|guidance)|прогноз\w*\s+" + _W + r"(?:повышен\w*|улучшен\w*)", "прогноз повышен", 6, "decision"),
    ("guide_down", r"(?:понизи\w+|ухудши\w+|снизи\w+)\s+" + r"(?:\w+\s+){0,2}(?:прогноз|гайденс|guidance)|прогноз\w*\s+" + _W + r"(?:понижен\w*|ухудшен\w*|снижен\w*)", "прогноз понижен", -6, "decision"),
    ("dil_cancel", r"(?:отказ\w*|отмен\w+|отклон\w+)\s+" + _W + r"(?:допэмисси|дополнительн\w+\s+эмисси|spo)|не\s+будет\s+(?:проводить\s+)?(?:допэмисси|spo)|(?:допэмисси\w*|spo)\s+(?:\w+\s+){0,2}(?:отмен\w+|отклон\w+|не\s+состо\w+)", "отмена допэмиссии", 3, "decision"),
    ("dilution", r"допэмисси|дополнительн\w+\s+эмисси|\bspo\b|вторичн\w+\s+размещени\w+\s+акци|дополнительн\w+\s+выпуск\w*\s+акци", "допэмиссия", -8, "decision"),
    ("delist", r"делистинг|переведут\s+в\s+(?:третий|3-?й)\s+эшелон|исключ\w+\s+из\s+(?:списка|котировальн)", "делистинг", -9, "decision"),
    ("index_add", r"включ\w+\s+(?:\w+\s+){0,4}в\s+(?:базу\s+расч\w+\s+)?индекс\w*\s+(?:мосбирж|moex|imoex|msci|ftse|rts|ртс)", "включение в индекс", 6, "decision"),
    ("index_del", r"исключ\w+\s+(?:\w+\s+){0,4}из\s+(?:базы\s+расч\w+\s+)?индекс\w*\s+(?:мосбирж|moex|imoex|msci|ftse|rts|ртс)", "исключение из индекса", -6, "decision"),
    ("split", r"\bсплит\w*|дроблени\w+\s+акци", "сплит акций", 3, "decision"),
    ("offer", r"(?:обязательн\w+\s+|добровольн\w+\s+)?оферт\w+\s+" + _W + r"акци|выкуп\w*\s+акци\w+\s+у\s+миноритар|принудительн\w+\s+выкуп\s+акци", "оферта", 7, "decision"),
    ("sanc_lift", r"(?:снят\w+|сняли|снимут|отмен\w+)\s+" + _W + r"санкци", "снятие санкций", 7, "decision"),
    ("sanctions", r"(?:попал\w*|включ\w+|внес\w+|внесл\w+)\s+(?:\w+\s+){0,5}(?:в\s+(?:\w+\s+){0,2}санкцион\w+\s+список|под\s+(?:\w+\s+){0,2}санкци)|санкци\w+\s+против\b", "санкции", -9, "decision"),
    ("bankrupt", r"банкротств|внешн\w+\s+управлени|технически\w+\s+дефолт|дефолт\s+по\b|не\s+смог\w*\s+(?:погасить|выплатить)|реструктуризаци\w+\s+долг", "банкротство/дефолт", -10, "decision"),
    ("seizure", r"национализац|изъят\w+\s+(?:\w+\s+){0,2}(?:в\s+доход\s+государств|активы|акци)|арест\w*\s+(?:\w+\s+){0,2}(?:акци|активы|имуществ|счет)", "национализация/арест", -9, "decision"),
    ("fine", r"оштрафова\w+|штраф\w*\s+(?:в\s+размере|на\s+\d)|иск\s+(?:на|о\s+взыскании)|взыска\w+\s+с\b", "штраф/иск", -4, "decision"),
    ("accident", r"(?:пожар|взрыв|авари\w+)\s+(?:\w+\s+){0,3}(?:на|в)\s+|остановил\w*\s+(?:\w+\s+){0,2}(?:работу|производство|добычу|завод)|"
                 r"атак\w+\s+(?:\w+\s+){0,2}(?:дрон\w*|бпла)\s+(?:\w+\s+){0,3}(?:нпз|завод\w*|предприяти\w+|нефтебаз\w+|терминал\w*|порт\w*)", "авария/атака на актив", -6, "decision"),
    ("mgmt_exit", r"(?:уходит|уйдет|ушел|покида\w+|освобожд\w+)\s+(?:в\s+отставку\s+|с\s+поста\s+|от\s+должности\s+)?(?:\w+\s+){0,3}(?:глав\w+|гендиректор\w*|генеральн\w+\s+директор\w*|председател\w+\s+правлени\w+|президент\w*)|"
                  r"отставк\w+\s+(?:\w+\s+){0,3}(?:глав\w+|гендиректор\w*|генерального\s+директора|председател\w+)", "уход руководителя", -5, "decision"),
    ("contract", r"(?:заключи\w+|подписа\w+|получи\w+|выигра\w+)\s+" + _W + r"(?:контракт|соглашени|тендер|заказ)\s+(?:\w+\s+){0,6}(?:млрд|трлн)", "крупный контракт", 5, "decision"),
    ("ops_up", r"(?:добыч\w+|производств\w+|продаж\w+|пассажиропоток|грузооборот|выпуск\w*)\s+" + _W + r"(?:вырос\w*|увеличи\w+|рекорд\w*)|(?:увеличи\w+|нарасти\w+|нарастил\w*)\s+" + _W + r"(?:добыч\w+|производств\w+|продаж\w+|пассажиропоток|грузооборот)", "рост операционных показателей", 4, "decision"),
    ("ops_down", r"(?:добыч\w+|производств\w+|продаж\w+|пассажиропоток|грузооборот|выпуск\w*)\s+" + _W + r"(?:снизи\w+|сократи\w+|упал\w*|уменьши\w+)|(?:снизи\w+|сократи\w+|уменьши\w+)\s+" + _W + r"(?:добыч\w+|производств\w+|продаж\w+|пассажиропоток|грузооборот)", "снижение операционных показателей", -4, "decision"),
    ("rating_up", r"(?:повыси\w+|улучши\w+)\s+" + _W + r"(?:рекомендаци\w+|рейтинг|целев\w+\s+цен)", "повышение рекомендации", 3, "decision"),
    ("rating_down", r"(?:понизи\w+|ухудши\w+|снизи\w+)\s+" + _W + r"(?:рекомендаци\w+|рейтинг|целев\w+\s+цен)", "понижение рекомендации", -3, "decision"),
]
EVENT_RULES = [(rid, _re.compile(rx), ev, w, st) for rid, rx, ev, w, st in _EVENT_RULES_RAW]
_RATE_RX = _re.compile(r"(?:банк\s+росси\w+|цб(?:\s+рф)?)\s+(?:\w+\s+){0,2}(повыси\w+|снизи\w+|сохрани\w+|понизи\w+)\s+(?:\w+\s+){0,2}ключев\w+\s+ставк")
_PCT_RX = _re.compile(r"на\s+(\d+(?:[.,]\d+)?)\s*%")
_YIELD_RX = _re.compile(r"доходност\w+\s+(?:\w+\s+){0,2}(\d+(?:[.,]\d+)?)\s*%")
_RESULT_RULES = {"profit_up", "profit_down", "rev_up", "rev_down", "ops_up", "ops_down", "profit_rec"}

# новые события - сколько дней учитывать (старые уже есть в EVENT_DURATION_DAYS)
EVENT_DURATION_DAYS.update({"дивиденды ниже ожиданий": 5, "рост дивидендов": 5, "дивиденды утверждены": 3, "отмена байбека": 5,
                            "снижение прибыли": 3, "снижение выручки": 2, "банкротство/дефолт": 10, "национализация/арест": 10,
                            "делистинг": 10, "оферта": 7, "включение в индекс": 3, "исключение из индекса": 3, "снятие санкций": 5,
                            "уход руководителя": 3, "прогноз повышен": 3, "прогноз понижен": 3})

def classify_news_v2(title: str, desc: str = "") -> dict:
    """Тип контента + событие. Возвращает поля, совместимые с classify_news_item(), плюс stage/certainty/kind/rule."""
    t = _nz(title)
    core = t if len(t) >= 25 else _nz(title + " " + (desc or "")[:200])
    res = {"event": "новость", "weight": 0, "is_corporate": False, "is_opinion": False, "is_fact": False, "kind": "other",
           "stage": "decision", "certainty": "fact", "rule": "", "numbers": {}, "price_move": 0, "macro_dir": None}
    if _AD_RX.search(_nz(title + " " + (desc or "")[:300])):
        res.update(kind="ad", certainty="spam"); return res
    if _WRAP_RX.search(core):
        res.update(kind="wrap"); return res
    if t.endswith("?"):
        res.update(kind="other", certainty="question"); return res
    mr = _RATE_RX.search(core)
    if mr:
        verb = mr.group(1)
        res.update(kind="macro", event="решение по ключевой ставке", rule="rate", is_fact=True,
                   macro_dir={"повыс": -1, "снизи": 1, "понизи": 1, "сохра": 0}.get(verb[:5], 0))
        return res
    hit = None
    for rid, rx, ev, w, st in EVENT_RULES:
        if rx.search(core):
            hit = (rid, ev, w, st); break
    if hit is None:
        if _PRICE_RX.search(core):
            res.update(kind="price", price_move=1 if _PRICE_UP.search(core) else -1)
        elif _OPINION_RX.search(core):
            res.update(kind="opinion", is_opinion=True, certainty="opinion")
        return res
    rid, ev, w, stage = hit
    res.update(kind="corporate", event=ev, weight=w, stage=stage, rule=rid, is_corporate=True, is_fact=True)
    if _PRICE_RX.search(core):
        res["price_move"] = 1 if _PRICE_UP.search(core) else -1       # событие + «акции уже выросли» - признак «в цене»
    if _RUMOR_RX.search(core):
        res.update(certainty="rumor", stage="rumor")
    elif _PROPOSAL_RX.search(core) and stage == "decision":
        res["stage"] = "proposal"
    elif _PLAN_RX.search(core) and stage in ("decision", "recommendation", "proposal"):
        res["stage"] = "plan"
    if _OPINION_RX.search(core) and rid not in ("rating_up", "rating_down"):
        res.update(is_opinion=True)
        if res["certainty"] == "fact" and not _re.search(r"совет\w*\s+директор|собрани\w+\s+акционер|раскры|сообщил\w*\s+(?:компани|эмитент)", core):
            res["certainty"] = "opinion"
    if rid in ("rating_up", "rating_down"):
        res.update(is_opinion=True, certainty="opinion")
    # ожидания рынка
    if _BELOW_EXP.search(core) and w > 0 and rid in _RESULT_RULES | {"div_recommend", "div_announce", "div_raise"}:
        res.update(weight=0, certainty="mixed")                      # «выросла, но ниже ожиданий» - неоднозначно
    elif _ABOVE_EXP.search(core) and w < 0 and rid in _RESULT_RULES:
        res.update(weight=0, certainty="mixed")
    elif _ABOVE_EXP.search(core) and w > 0:
        res["weight"] = min(10, int(round(w * 1.2)))
    # масштаб цифрами
    if rid in _RESULT_RULES:
        pm = _PCT_RX.search(core)
        if pm:
            pct = float(pm.group(1).replace(",", "."))
            res["numbers"]["pct"] = pct
            f = 0.6 if pct < 5 else (1.0 if pct < 20 else (1.15 if pct < 50 else 1.3))
            res["weight"] = int(max(-10, min(10, round(res["weight"] * f))))
    if rid in ("div_recommend", "div_announce", "div_raise", "div_above"):
        ym = _YIELD_RX.search(core)
        if ym:
            y = float(ym.group(1).replace(",", "."))
            res["numbers"]["yield"] = y
            res["weight"] = int(max(-10, min(10, round(res["weight"] * (1.25 if y >= 12 else (1.1 if y >= 8 else (0.6 if y < 3 else 1.0)))))))
    return res


# ───────── вес новости ─────────
STAGE_FACTOR = {"decision": 1.0, "recommendation": 0.9, "proposal": 0.7, "plan": 0.4, "rumor": 0.35}
CERT_FACTOR = {"fact": 1.0, "mixed": 0.0, "opinion": 0.5, "rumor": 0.4, "conflict": 0.0, "spam": 0.0, "question": 0.0}
RK_NEWS_REACT = "moex:news:reactions"
RK_NEWS_EVT = "moex:news:events_v2"      # v45: журнал ВСЕХ событий по тикерам (event study)
EVT_HORIZONS_MIN = (15, 60, 240)
_evt_queue: list = []
_event_mult: dict = {"ts": 0.0, "map": {}}

def event_multiplier(event: str) -> float:
    """Поправка по ФАКТИЧЕСКОЙ реакции цены на этот тип события (см. news_reaction_loop): если события типа X
    стабильно двигают цену не туда, куда мы предполагали, - вес режется автоматически."""
    now = time.time()
    if now - _event_mult["ts"] > 600:
        _event_mult["ts"] = now
        try:
            agg = news_reaction_stats()
        except Exception:
            agg = {}
        def _evm(a):                                   # v45: не трогаем вес по шуму: нужен n>=30 и |z|>=2 относительно 50%
            z = (a["hit"] - 0.5) / ((0.25 / a["n"]) ** 0.5)
            if z <= -2.0:
                return 0.5 if a["hit"] < 0.40 else 0.75
            return 1.1 if z >= 2.0 else 1.0
        _event_mult["map"] = {ev: _evm(a) for ev, a in agg.items() if a["n"] >= 30}
    return _event_mult["map"].get(event, 1.0)

def compute_weight(story: dict) -> int:
    base = story["cls"]["weight"]
    if story.get("w_override") is not None:
        base = story["w_override"]
    if not base:
        return 0
    st = STAGE_FACTOR.get(story["stage"], 1.0)
    ce = CERT_FACTOR.get(story["certainty"], 1.0)
    rel = 0.5 + 0.5 * story["rel"]
    corr = 1.1 if story["n_sources"] >= 2 else 1.0
    if story["tier"] >= 3 and story["n_sources"] < 2:
        corr *= 0.7                                        # одиночный Telegram/блог без подтверждения
    if story.get("groups", 1) >= 2 and not story.get("llm"):
        corr *= 0.5                                        # несколько компаний в заголовке - направление для каждой неясно
    w = base * st * ce * rel * corr * story.get("novelty", 1.0) * event_multiplier(story["event"])
    cap = 3 if story["certainty"] == "rumor" else (4 if story["certainty"] == "opinion" else 10)
    return int(round(max(-cap, min(cap, w))))

# ───────── проверка ИИ (опционально, со строгой схемой) ─────────
# ИИ НЕ придумывает вес «с нуля» без доказательства: каждая оценка с направлением обязана содержать ДОСЛОВНУЮ
# цитату из текста новости, тикер - только из найденных у новости, иначе оценка отбрасывается как галлюцинация.
_LLM_KINDS = {"corporate_event", "financial_results", "dividend", "ma", "regulatory", "macro", "commodity", "analyst_view",
              "price_commentary", "market_wrap", "rumor", "ad", "other"}
_LLM_DIR = {"bullish": 1, "bearish": -1, "neutral": 0}
_LLM_STAGES = {"decision", "proposal", "plan", "rumor"}
_LLM_HORIZON = {"immediate": 1.0, "intraday": 1.0, "swing": 0.5, "background": 0.25}
_llm_cache: dict = {}
_llm_calls: list = []

def _llm_budget_ok(per_hour: int) -> bool:
    cut = time.time() - 3600
    while _llm_calls and _llm_calls[0] < cut:
        _llm_calls.pop(0)
    return len(_llm_calls) < per_hour

def llm_should_verify(story: dict, now: float) -> bool:
    if story.get("llm_tried") or story["kind"] in ("ad", "wrap", "price"):
        return False
    if not any(r == "subject" for r in story["tickers"].values()):
        return False
    if (now - story["first_ts"]) > 120 * 60 or len(story["title"]) < 25:
        return False
    cls = story["cls"]
    if cls["kind"] == "corporate" and abs(cls["weight"]) >= 6:
        return True                                          # высокий вес - проверяем вторым мнением
    if cls["certainty"] == "mixed" or story.get("groups", 1) >= 2:
        return True
    return cls["kind"] in ("other", "opinion") and story["tier"] <= 2   # агентство/официальный источник, а правила не поняли

def _llm_prompt(batch: list[dict]) -> str:
    rows = []
    for i, s in enumerate(batch):
        tk = ", ".join(t for t, r in s["tickers"].items() if r == "subject") or "нет"
        rows.append(f'[{i}] Заголовок: {s["title"]}\n    Текст: {(s["desc"] or "-")[:300]}\n    Найденные эмитенты: {tk}')
    return ("Ты - строгий редактор финансовых новостей Мосбиржи. Для КАЖДОЙ новости определи, что это за материал и как он повлияет на "
            "цену акций указанного эмитента ВНУТРИ ТЕКУЩЕГО ДНЯ.\n\nНовости:\n" + "\n".join(rows) + "\n\n"
            "Правила (важно):\n"
            "1. Опирайся ТОЛЬКО на текст выше. Ничего не додумывай и не используй память о событиях.\n"
            "2. ticker - только из списка «Найденные эмитенты» или null.\n"
            "3. Если новость описывает уже случившееся движение цены («акции выросли/упали») - kind=price_commentary, direction=neutral: это следствие, а не причина.\n"
            "4. Реклама - ad; обзор/итоги торгов/дайджест - market_wrap; прогнозы и рекомендации аналитиков - analyst_view; слухи («источники», «может») - stage=rumor.\n"
            "5. direction: bullish/bearish - только если из текста ясно следует рост/падение акций этого эмитента; иначе neutral. Не уверен - neutral и низкая confidence.\n"
            "6. stage: decision - уже решено/свершилось; proposal - предложено/рекомендовано; plan - планируется/рассматривается; rumor - слух.\n"
            "7. novel=false, если это пересказ давно известного факта.\n"
            "8. evidence - ДОСЛОВНАЯ цитата (до 12 слов) из заголовка/текста, обосновывающая direction. Для neutral можно пустую строку.\n\n"
            'Ответь СТРОГО JSON без пояснений: {"items":[{"id":0,"ticker":"SBER"|null,"kind":"corporate_event|financial_results|dividend|ma|regulatory|'
            'macro|commodity|analyst_view|price_commentary|market_wrap|rumor|ad|other","direction":"bullish|bearish|neutral","magnitude":0-5,'
            '"stage":"decision|proposal|plan|rumor","novel":true|false,"horizon":"immediate|intraday|swing|background","evidence":"...","confidence":0-100}]}')

def validate_llm_items(raw: str, batch: list[dict]) -> dict:
    """{индекс: проверенный dict}. Всё, что не проходит схему/цитату, отбрасывается (нейтрально)."""
    out: dict = {}
    m = _re.search(r"\{.*\}", raw or "", _re.S)
    if not m:
        return out
    try:
        obj = json.loads(m.group(0))
    except Exception:
        return out
    for it in obj.get("items", []) if isinstance(obj, dict) else []:
        try:
            i = int(it["id"])
            s = batch[i]
            kind, direction = str(it["kind"]).strip(), str(it["direction"]).strip().lower()
            stage = str(it.get("stage", "decision")).strip().lower()
            hor = str(it.get("horizon", "intraday")).strip().lower()
            mag, conf = int(it.get("magnitude", 0)), int(it.get("confidence", 0))
            if kind not in _LLM_KINDS or direction not in _LLM_DIR or stage not in _LLM_STAGES or hor not in _LLM_HORIZON:
                continue
            tk = it.get("ticker")
            if tk is not None and tk not in s["tickers"]:
                continue                                           # тикер не из найденных - галлюцинация
            ev = _nz(str(it.get("evidence", "")))
            hay = _nz(s["title"] + " " + (s["desc"] or ""))
            if _LLM_DIR[direction] != 0 and (len(ev) < 6 or ev not in hay):
                direction, conf = "neutral", 0                    # направление без дословной цитаты - не принимаем
            out[i] = {"kind": kind, "direction": direction, "magnitude": max(0, min(5, mag)), "stage": stage,
                      "novel": bool(it.get("novel", True)), "horizon": hor, "confidence": max(0, min(100, conf)), "evidence": ev[:120]}
        except Exception:
            continue
    return out

def merge_rule_llm(story: dict, llm: dict) -> None:
    """Правила + ИИ: при расхождении по направлению - вес 0 (лучше промолчать, чем ошибиться)."""
    cls = story["cls"]
    story["llm"] = llm
    k = llm["kind"]
    if llm["confidence"] < 60 and k not in ("ad", "market_wrap"):
        return                                                    # ИИ не уверен - остаёмся на правилах
    if k in ("ad", "market_wrap", "price_commentary"):
        story["w_override"], story["kind"] = 0, {"ad": "ad", "market_wrap": "wrap", "price_commentary": "price"}[k]
        return
    if k == "analyst_view":
        story["certainty"] = "opinion"
    rd = (cls["weight"] > 0) - (cls["weight"] < 0)
    ld = _LLM_DIR[llm["direction"]]
    base = story.get("w_override") if story.get("w_override") is not None else cls["weight"]
    if rd and ld and rd != ld:
        story["w_override"], story["certainty"] = 0, "conflict"
    elif rd and llm["direction"] == "neutral":
        story["w_override"] = int(round(base * 0.5))
    elif not rd and ld:
        story["w_override"] = ld * min(6, 2 * llm["magnitude"])
        story["event"] = story["event"] if story["event"] != "новость" else f"оценка ИИ: {k}"
        story["kind"] = "corporate"
    if llm["stage"] in ("plan", "rumor") and story["stage"] in ("decision", "recommendation", "proposal"):
        story["stage"] = llm["stage"]
        if llm["stage"] == "rumor":
            story["certainty"] = "rumor"
    ov = story.get("w_override") if story.get("w_override") is not None else base
    f = _LLM_HORIZON[llm["horizon"]] * (1.0 if llm["novel"] else 0.4)
    story["w_override"] = int(round(ov * f))

async def llm_verify_batch(batch: list[dict]) -> int:
    """Один вызов ИИ на пачку (до 6 новостей). Возвращает число принятых оценок."""
    todo = []
    for s in batch:
        key = _hashlib.sha1((s["title"] + (s["desc"] or "")[:300]).encode()).hexdigest()
        s["llm_key"] = key
        s["llm_tried"] = True
        if key in _llm_cache:
            if _llm_cache[key]:
                merge_rule_llm(s, _llm_cache[key])
            continue
        todo.append(s)
    if not todo:
        return 0
    try:
        loop = asyncio.get_event_loop()
        await _ai_rate_limiter.acquire()
        _llm_calls.append(time.time())
        raw = await loop.run_in_executor(None, lambda: _gemini_call(_llm_prompt(todo), max_tokens=900, json_mode=True))
    except Exception as e:
        logger.warning(f"news llm: {e}")
        return 0
    res = validate_llm_items(raw, todo)
    for i, s in enumerate(todo):
        _llm_cache[s["llm_key"]] = res.get(i)
        if res.get(i):
            merge_rule_llm(s, res[i])
    if len(_llm_cache) > 3000:
        for k in list(_llm_cache)[:1000]:
            _llm_cache.pop(k, None)
    return len(res)


# ───────── хранилище, кластеризация, адаптер ─────────
from collections import deque as _deque
_news_store: dict = {}
_story_key: dict = {}
_news_dropped = _deque(maxlen=80)
_ingest_state: dict = {"last_ok": 0.0, "cycles": 0, "new_last": 0, "last_new_ts": 0.0, "total_new": 0}
_event_seen: dict = {}
_reaction_queue: list = []
_EMOJI_RX = _re.compile(r"[^\w\s%+\-.,:]", _re.U)

def _norm_key(title: str) -> str:
    t = _re.sub(r"https?://\S+", "", _nz(title))
    return _re.sub(r"\s+", " ", _EMOJI_RX.sub(" ", t)).strip()[:160]

def _tokens(key: str) -> set:
    return {w[:5] for w in key.split() if len(w) >= 4}

def _numbers(key: str) -> set:
    return set(_re.findall(r"\d+(?:[.,]\d+)?", key))

def _family(src_id: str) -> str:
    """Независимость источников: РИА/Интерфакс и их Telegram - один источник, а не два подтверждения."""
    return "interfax" if "interfax" in src_id else src_id

def _drop(reason: str, title: str, src: str) -> None:
    _news_dropped.append((time.time(), reason, title[:110], src))

def _recompute_meta(s: dict) -> None:
    srcs = s["sources"].values()
    good = [v["ts"] for v in srcs if v["date_ok"]]
    s["first_ts"] = min(good) if good else min(v["ts"] for v in srcs)       # САМОЕ РАННЕЕ время - для «уже в цене»
    s["tier"] = min(v["tier"] for v in srcs)
    s["rel"] = max(v["rel"] for v in srcs)
    s["n_sources"] = len({_family(k) for k in s["sources"]})

def _find_story(key: str, now: float) -> str | None:
    sid = _story_key.get(key)
    if sid in _news_store:
        return sid
    tk, nums = _tokens(key), _numbers(key)
    if len(tk) < 3:
        return None
    for sid, s in _news_store.items():
        if now - s["first_ts"] > 6 * 3600:
            continue
        inter = len(tk & s["tok"])
        if inter < 3 or inter / min(len(tk), len(s["tok"])) < 0.7:
            continue
        if nums and s["nums"] and not (nums & s["nums"]):
            continue                                       # разные цифры - разные факты (34 руб. и 35 руб.)
        return sid
    return None

def _finalize(s: dict) -> None:
    s["weight"] = compute_weight(s)

def _ingest_item(src: dict, it: dict, now: float) -> bool:
    title = _strip_html(it.get("title", "")).strip()
    if len(title) < 8:
        return False
    desc = _strip_html(it.get("desc", ""))[:400]
    key = _norm_key(title)
    item_id = _hashlib.sha1((src["id"] + key).encode()).hexdigest()[:16]
    event_ts, date_ok = resolve_event_ts(parse_pub(it.get("pub")), item_id, now)
    if now - event_ts > _MAX_AGE_SEC:
        return False
    sinfo = {"ts": event_ts, "date_ok": date_ok, "tier": src["tier"], "rel": src["rel"], "link": it.get("link", "")}
    sid = _find_story(key, now)
    if sid:
        s = _news_store[sid]
        if src["id"] not in s["sources"]:
            s["sources"][src["id"]] = sinfo
            _recompute_meta(s)
            _finalize(s)
        return False
    cls = classify_news_v2(title, desc)
    kind = cls["kind"]
    if kind == "ad":
        _drop("реклама", title, src["id"]); return False
    if kind == "wrap":
        _drop("обзор/итоги торгов", title, src["id"]); return False
    lk = link_entities(title, desc)
    if lk["groups"] >= 4:
        _drop("дайджест (4+ эмитентов)", title, src["id"]); return False
    low = _nz(title + " " + desc)
    sectors = [sec for sec, kws in SECTOR_KEYWORDS.items() if any(_search_word_in_text(kw, low) for kw in kws)]
    if not lk["tickers"] and kind not in ("macro", "corporate") and not sectors:
        _drop("нет эмитента/сектора", title, src["id"]); return False
    sid = _hashlib.sha1(key.encode()).hexdigest()[:12]
    s = {"id": sid, "title": title[:220], "desc": desc, "link": it.get("link", ""), "sources": {src["id"]: sinfo}, "tickers": lk["tickers"],
         "groups": max(1, lk["groups"]), "sectors": sectors, "cls": cls, "kind": kind, "stage": cls["stage"], "certainty": cls["certainty"],
         "event": cls["event"], "tok": _tokens(key), "nums": _numbers(key), "novelty": 1.0, "llm": None, "added": now, "facts_saved": set(),
         "w_override": None, "weight": 0, "tier": 3, "rel": 0.5, "n_sources": 1, "first_ts": event_ts}
    _recompute_meta(s)
    if cls["event"] != "новость" and cls["event"] != "дивиденды: заседание":
        for tk, role in lk["tickers"].items():
            if role != "subject":
                continue
            prev = _event_seen.get((tk, cls["event"]))
            if prev is not None and s["first_ts"] - prev > 6 * 3600 and date_ok:
                s["novelty"] = 0.4                         # то же событие по этому тикеру уже было - в цене
            _event_seen[(tk, cls["event"])] = min(prev, s["first_ts"]) if prev else s["first_ts"]
    _finalize(s)
    _news_store[sid] = s
    _story_key[key] = sid
    return True

def _prune_store(now: float) -> None:
    for sid in [k for k, v in _news_store.items() if now - v["first_ts"] > _MAX_AGE_SEC]:
        _news_store.pop(sid, None)
    for k in [k for k, v in _story_key.items() if v not in _news_store]:
        _story_key.pop(k, None)
    for k in [k for k, v in _first_seen.items() if now - v > _MAX_AGE_SEC + 3600]:
        _first_seen.pop(k, None)

async def news_ingest_cycle() -> int:
    """Один проход: все источники параллельно -> разбор каждой записи ОДИН раз -> кластер -> оценка. Возвращает число новых новостей."""
    srcs = news_sources()
    sem = asyncio.Semaphore(8)

    async def one(src):
        async with sem:
            try:
                return src, await asyncio.wait_for(fetch_source_items(src), timeout=25)
            except Exception as e:
                _health_fail(src["id"], f"{type(e).__name__}: {e}")
                return src, None
    results = await asyncio.gather(*[one(s) for s in srcs])
    now, n_new = time.time(), 0
    for src, items in results:
        if not items:
            if items is None or items == []:
                _health_fail(src["id"], _why_dead(src))
            continue
        newest = 0.0
        for it in items:
            try:
                if _ingest_item(src, it, now):
                    n_new += 1
                ts = parse_pub(it.get("pub"))
                if ts and ts <= now + _FUTURE_TOLERANCE:
                    newest = max(newest, ts)
            except Exception as e:
                logger.debug(f"ingest {src['id']}: {e}")
        _health_ok(src["id"], len(items), newest or None)
    # проверка ИИ для спорных и важных
    st = get_bot_settings()
    try:
        if int(st.get("news_llm_enabled", 1) or 0) and _ai_provider_available() and get_ai_enabled():
            cand = sorted([s for s in _news_store.values() if llm_should_verify(s, now)], key=lambda s: -s["first_ts"])[:18]
            for i in range(0, len(cand), 6):
                if not _llm_budget_ok(int(st.get("news_llm_per_hour", 60) or 60)):
                    break
                await llm_verify_batch(cand[i:i + 6])
                for s in cand[i:i + 6]:
                    _finalize(s)
    except Exception as e:
        logger.warning(f"news llm stage: {e}")
    # реакции цены (обратная связь по типам событий)
    try:
        if get_session_phase().get("trade"):
            for s in _news_store.values():
                if s.get("react_reg") or abs(s["weight"]) < 6 or now - s["first_ts"] > 900:
                    continue
                s["react_reg"] = True
                for tk, role in list(s["tickers"].items())[:3]:
                    if role == "subject":
                        _reaction_queue.append({"sid": s["id"], "ticker": tk, "event": s["event"], "dir": 1 if s["weight"] > 0 else -1,
                                                "t0": now, "p0": None, "m30": None})
    except Exception:
        pass
    # v45: журнал всех событий по тикерам (не только |вес|>=6): цена при обнаружении, затем +15м/+1ч/+4ч/+сутки
    try:
        _is_night = not get_session_phase().get("trade")      # v52: ночные/вечерне-клиринговые новости тоже пишем: меряем реакцию к утру
        if True:
            for s in _news_store.values():
                if s.get("evt_reg") or s.get("kind") == "price" or now - s["first_ts"] > 1800:
                    continue
                s["evt_reg"] = True
                for tk, role in list(s["tickers"].items())[:3]:
                    if role == "subject" and tk in MOEX_STOCKS and len(_evt_queue) < 600:
                        _evt_queue.append({"sid": s["id"], "ticker": tk, "event": s.get("event", "?"), "kind": s.get("kind", ""),
                                           "w": int(s.get("weight", 0)), "tier": s.get("tier", 3), "cert": s.get("certainty", ""),
                                           "ns": s.get("n_sources", 1), "pub": s["first_ts"], "t0": now,
                                           "lag_min": round(max(0.0, now - s["first_ts"]) / 60, 1), "p0": None, "r": {},
                                           "night": _is_night, "mdate": _evt_next_morning() if _is_night else ""})
    except Exception:
        pass
    _prune_store(now)
    _ingest_state.update(last_ok=now, cycles=_ingest_state["cycles"] + 1, new_last=n_new)
    if n_new:
        _ingest_state["last_new_ts"] = now
        _ingest_state["total_new"] += n_new
    return n_new

def _story_to_item(s: dict, ticker: str, now: float, is_sector: bool = False) -> dict:
    role = s["tickers"].get(ticker)
    age = max(0.0, (now - s["first_ts"]) / 60)
    best = min(s["sources"].items(), key=lambda kv: (kv[1]["tier"], kv[1]["ts"]))[0]
    w = s["weight"] if not is_sector else 0
    unconf = s["tier"] >= 3 and s["n_sources"] < 2
    is_fact = s["kind"] == "corporate" and s["certainty"] == "fact" and w != 0
    from email.utils import format_datetime as _fmt_dt
    return {
        "title": s["title"], "link": s["link"], "pub": _fmt_dt(datetime.fromtimestamp(s["first_ts"], tz=timezone.utc)),
        "source": best, "desc": s["desc"][:300], "source_tier": s["tier"],
        "is_specific": role == "subject" and not is_sector, "is_fact": is_fact, "is_opinion": s["certainty"] in ("opinion",) or s["cls"].get("is_opinion", False),
        "is_corporate": s["kind"] == "corporate", "event": s["event"], "weight": w,
        "effective_weight": w if age <= NEWS_MAX_AGE_MINUTES else 0,
        "matched": [ticker.lower()], "age_min": round(age, 0),
        "role": role or "sector", "stage": s["stage"], "certainty": s["certainty"], "kind": s["kind"], "n_sources": s["n_sources"],
        "sources": sorted(s["sources"]), "unconfirmed": unconf, "base_weight": s["cls"]["weight"], "rule": s["cls"]["rule"],
        "llm": s.get("llm"), "price_move": s["cls"].get("price_move", 0), "story_id": s["id"],
        "date_ok": any(v["date_ok"] for v in s["sources"].values()), "is_sector_relevant": is_sector,
    }

def _sort_key(x: dict):
    freshness = 0 if x["age_min"] <= 30 else (1 if x["age_min"] <= 120 else 2)
    if x["is_corporate"] and x["is_fact"]:
        return (freshness, -abs(x["weight"]))
    if x["is_fact"]:
        return (freshness + 1, -abs(x["weight"]))
    if x["is_specific"] and not x["is_opinion"]:
        return (freshness + 2, 0)
    return (5, 0)

def get_ticker_news(ticker: str, sector: str = "") -> list[dict]:
    now = time.time()
    tk = ticker.upper()
    items, sector_items = [], []
    for s in _news_store.values():
        if s["kind"] in ("ad", "wrap"):
            continue
        role = s["tickers"].get(tk)
        if role:
            it = _story_to_item(s, tk, now)
            items.append(it)
            if (s["kind"] == "corporate" and role == "subject" and it["is_fact"] and it["weight"] != 0
                    and s["stage"] in ("decision", "recommendation") and not it["unconfirmed"] and tk not in s["facts_saved"]):
                s["facts_saved"].add(tk)
                _save_ticker_fact(tk, s["event"], it["weight"], s["title"], s["desc"])     # «долгоживущие» факты (дивиденды, допэмиссия...)
        elif sector and sector in s["sectors"] and not s["tickers"]:
            sector_items.append(_story_to_item(s, tk, now, is_sector=True))
    items.sort(key=_sort_key)
    sector_items.sort(key=lambda x: x["age_min"])
    return (items + sector_items[:3])[:10]

def get_market_news(limit: int = 10) -> list[dict]:
    now = time.time()
    rows = [s for s in _news_store.values() if s["kind"] in ("corporate", "macro") and now - s["first_ts"] <= 180 * 60]
    rows.sort(key=lambda s: (-abs(s["weight"]), s["first_ts"] * -1))
    out = []
    for s in rows[:limit]:
        tk = next(iter(s["tickers"]), "")
        it = _story_to_item(s, tk, now)
        it["is_specific"] = False
        out.append(it)
    return out

def _news_store_ready() -> bool:
    return _ingest_state["last_ok"] > 0 and time.time() - _ingest_state["last_ok"] < 900

async def fetch_russian_news(ticker: str = "", sector: str = "") -> list[dict]:
    """Новости по тикеру из хранилища v2 (разобраны один раз, дедуплицированы, классифицированы). Если движок выключен
    (news_engine_v2=0) или цикл приёма давно не отрабатывал - прежняя реализация."""
    try:
        if int(get_bot_settings().get("news_engine_v2", 1) or 0) and _news_store_ready():
            return get_ticker_news(ticker, sector) if ticker else get_market_news()
    except Exception as e:
        logger.warning(f"fetch_russian_news v2: {e}")
    return await _fetch_russian_news_legacy(ticker, sector)

async def news_ingest_loop(app) -> None:
    while True:
        try:
            _update_heartbeat("news_ingest")
            now = msk_now()
            t = now.hour * 60 + now.minute
            await news_ingest_cycle()
            busy = now.weekday() < 5 and 6 * 60 + 30 <= t < 23 * 60 + 55
            await asyncio.sleep(60 if busy else 300)
        except Exception as e:
            logger.error(f"news_ingest_loop: {e}", exc_info=True)
            await asyncio.sleep(60)


# ───────── обратная связь: как цена на самом деле реагирует на типы событий ─────────
async def news_reaction_loop(app) -> None:
    """Для каждой сильной новости фиксируем цену в момент обнаружения и через 30/60 минут. По накопленной
    статистике event_multiplier() режет вес типов событий, которые двигают цену НЕ туда (см. /newsstats)."""
    while True:
        await asyncio.sleep(120)
        try:
            _update_heartbeat("news_reaction")
            now, keep = time.time(), []
            for q in _reaction_queue:
                info = MOEX_STOCKS.get(q["ticker"])
                if not info or now - q["t0"] > 5400:
                    continue
                if q["p0"] is None:
                    p = await fetch_last_price_tinkoff(info[0])
                    if p:
                        q["p0"] = p
                    keep.append(q)
                    continue
                age = now - q["t0"]
                if age >= 1800 and q["m30"] is None and get_session_phase().get("trade"):
                    p = await fetch_last_price_tinkoff(info[0])
                    if p:
                        q["m30"] = (p / q["p0"] - 1) * 100 * q["dir"]
                if age >= 3600 and q["m30"] is not None and get_session_phase().get("trade"):
                    p = await fetch_last_price_tinkoff(info[0])
                    if p:
                        _rpush_log(RK_NEWS_REACT, {"ts": datetime.now(timezone.utc).isoformat(timespec="seconds"), "ticker": q["ticker"],
                                                   "event": q["event"], "dir": q["dir"], "m30": round(q["m30"], 3),
                                                   "m60": round((p / q["p0"] - 1) * 100 * q["dir"], 3)}, max_len=2000)
                        continue
                keep.append(q)
            _reaction_queue[:] = keep
        except Exception as e:
            logger.warning(f"news_reaction_loop: {e}")

RK_PAPER = "moex:paper:swing"
PAPER_FILE = Path("paper_swing.json")
PAPER_BLACKLIST = {"CHMF", "MTSS", "X5", "YDEX", "OZON"}       # неверные/устаревшие FIGI
PAPER_TOP_N, PAPER_HOLD_DAYS, PAPER_MOM_DAYS, PAPER_SMA = 5, 10, 20, 50
PAPER_START_EQUITY = 100000.0

def _paper_state() -> dict:
    st = _load_json(RK_PAPER, PAPER_FILE, None)
    if not isinstance(st, dict) or "cash" not in st:
        st = {"cash": PAPER_START_EQUITY, "pos": {}, "last_run": "", "last_reb": None, "n_days": 0, "trades": [], "curve": [],
              "bench0": None, "started": "", "gate": None, "basket": None, "sma": None, "fees": 0.0}
    return st

def _paper_basket(closes: dict, n: int) -> list:
    """Равновесная корзина по дневным доходностям (корп. события >25% за день исключаются). Возвращает уровни корзины."""
    lvl, cur = [1.0], 1.0
    for i in range(1, n):
        rs = []
        for c in closes.values():
            a, b = c[i - 1], c[i]
            if a and b and a > 0 and abs(b / a - 1) <= 0.25:
                rs.append(b / a - 1)
        cur *= 1 + (sum(rs) / len(rs) if rs else 0.0)
        lvl.append(cur)
    return lvl

def paper_swing_step(closes: dict, opens_today: dict, dates: list, today: str, st: dict, side_pct: float = 0.06) -> list:
    """closes: {тикер: [закрытия за завершённые дни, None если нет]}, dates - те же дни; opens_today - цены открытия сегодня.
    Сигнал по завершённым дням, исполнение по открытию сегодня (как в бэктесте). Возвращает список сообщений."""
    msgs, n = [], len(dates)
    if n < PAPER_SMA + 1:
        return ["мало данных"]
    lvl = _paper_basket(closes, n)
    sma = sum(lvl[-PAPER_SMA:]) / PAPER_SMA
    gate = lvl[-1] > sma
    st.update(gate=bool(gate), basket=round(lvl[-1], 4), sma=round(sma, 4))
    if not st["started"]:
        st["started"], st["bench0"] = dates[-1], lvl[-1]
    # оценка портфеля по вчерашним закрытиям
    def mark(prices):
        return st["cash"] + sum(p["sh"] * (prices.get(tk) or p["px"]) for tk, p in st["pos"].items())
    last_close = {tk: c[-1] for tk, c in closes.items() if c[-1]}
    eq = mark(last_close)
    st["curve"].append([dates[-1], round(eq, 2), round(lvl[-1], 4)]); st["curve"] = st["curve"][-800:]
    st["n_days"] += 1
    idx = st["n_days"]
    due = st["last_reb"] is None or idx - st["last_reb"] >= PAPER_HOLD_DAYS or not st["pos"]
    def sell(tk, px):
        p = st["pos"].pop(tk); val = p["sh"] * px; fee = val * side_pct / 100
        st["cash"] += val - fee; st["fees"] += fee
        gross = (px / p["px"] - 1) * 100
        st["trades"].append({"tk": tk, "in": p["date"], "out": today, "gross": round(gross, 2), "net": round(gross - 2 * side_pct, 2)}); st["trades"] = st["trades"][-300:]
        msgs.append(f"продажа {tk} по {px:.2f} ({gross - 2 * side_pct:+.2f}% нетто)")
    if not gate:
        for tk in list(st["pos"]):
            if opens_today.get(tk):
                sell(tk, opens_today[tk])
        st["last_reb"] = None
    elif due:
        mom = {}
        for tk, c in closes.items():
            if c[-1] and c[-1 - PAPER_MOM_DAYS] and opens_today.get(tk):
                mom[tk] = c[-1] / c[-1 - PAPER_MOM_DAYS] - 1
        target = sorted(mom, key=mom.get)[-PAPER_TOP_N:]
        if len(target) >= 3:
            for tk in list(st["pos"]):
                if tk not in target and opens_today.get(tk):
                    sell(tk, opens_today[tk])
            total = st["cash"] + sum(p["sh"] * (opens_today.get(tk) or p["px"]) for tk, p in st["pos"].items())
            want = total / len(target)
            for tk in target:
                px = opens_today[tk]; have = st["pos"].get(tk, {}).get("sh", 0.0) * px
                diff = want - have
                diff = min(diff, st["cash"])
                if diff > 1:
                    fee = diff * side_pct / 100; sh = (diff - fee) / px
                    if tk in st["pos"]:
                        p = st["pos"][tk]; p["px"] = (p["px"] * p["sh"] + px * sh) / (p["sh"] + sh); p["sh"] += sh
                    else:
                        st["pos"][tk] = {"sh": sh, "px": px, "date": today}
                    st["cash"] -= diff; st["fees"] += fee
                    msgs.append(f"покупка {tk} по {px:.2f} на {diff:,.0f}")
            st["last_reb"] = idx
    return msgs

def paper_swing_text(st: dict | None = None) -> str:
    st = st or _paper_state()
    if not st.get("started"):
        return "📒 <b>Бумажный свинг-портфель</b>: пока не запускался (первый расчёт - в будний день после 10:10 МСК)."
    curve = st["curve"]; eq = curve[-1][1]; ret = (eq / PAPER_START_EQUITY - 1) * 100
    bench = (curve[-1][2] / st["bench0"] - 1) * 100 if st.get("bench0") else 0.0
    peak, dd = 0.0, 0.0
    for _, e, _b in curve:
        peak = max(peak, e); dd = min(dd, (e / peak - 1) * 100)
    tr = st["trades"]; avg = sum(t["net"] for t in tr) / len(tr) if tr else 0.0
    L = ["📒 <b>Бумажный свинг-портфель</b> (учёт, ордеров нет)",
         f"Правило: корзина выше SMA{PAPER_SMA} → топ-{PAPER_TOP_N} по росту за {PAPER_MOM_DAYS} дн., обновление раз в {PAPER_HOLD_DAYS} дн.; иначе деньги. Издержки учтены.",
         f"Фильтр сейчас: {'🟢 ВКЛ (покупаем)' if st.get('gate') else '🔴 ВЫКЛ (деньги)'}  (корзина {st.get('basket')} / SMA {st.get('sma')})",
         f"С {st['started']}: портфель {ret:+.1f}% | корзина (buy&hold, цены) {bench:+.1f}% | просадка {dd:.1f}% | комиссии {st['fees']:.0f} ₽",
         f"Закрытых сделок {len(tr)}, средняя {avg:+.2f}% нетто"]
    if st["pos"]:
        L.append("Позиции: " + ", ".join(f"{tk} ({p['px']:.2f})" for tk, p in st["pos"].items()))
    for t in tr[-4:]:
        L.append(f"  {t['tk']}: {t['in']}→{t['out']} {t['net']:+.2f}%")
    L.append("<i>Доказательством считается 100+ сделок и t>2; до этого - наблюдение.</i>")
    return "\n".join(L)

async def _paper_fetch(today: str):
    ex = datetime.now(timezone.utc).replace(tzinfo=None) - timedelta(days=230)
    hist: dict = {}; opens: dict = {}
    for tk, info in MOEX_STOCKS.items():
        if tk in PAPER_BLACKLIST:
            continue
        try:
            df = await fetch_candles_tinkoff(info[0], "CANDLE_INTERVAL_DAY", 300, dt_from_arg=ex)
        except Exception:
            df = None
        if df is None or len(df) < 60:
            continue
        ts = pd.to_datetime(df["timestamp"], utc=True).dt.tz_convert("Europe/Moscow")
        d = pd.DataFrame({"d": ts.dt.strftime("%Y-%m-%d"), "wd": ts.dt.weekday, "o": df["open"].values, "c": df["close"].values})
        d = d[d.wd < 5].drop_duplicates("d", keep="last")
        t = d[d.d == today]
        if len(t):
            opens[tk] = float(t.o.iloc[0])
        h = d[d.d < today]
        if len(h) >= 60:
            hist[tk] = dict(zip(h.d, h.c.astype(float)))
    if len(hist) < 12:
        return None
    dates = sorted({x for v in hist.values() for x in v})
    closes = {tk: [v.get(x) for x in dates] for tk, v in hist.items()}
    return closes, opens, dates

async def paper_swing_loop(app) -> None:
    while True:
        await asyncio.sleep(300)
        try:
            _update_heartbeat("paper_swing")
            now = msk_now(); today = now.strftime("%Y-%m-%d")
            if now.weekday() >= 5 or not is_trading_day_moex() or (now.hour, now.minute) < (10, 10):
                continue
            st = _paper_state()
            if st.get("last_run") == today:
                continue
            data = await _paper_fetch(today)
            if not data:
                continue
            closes, opens, dates = data
            if len(opens) < 8:
                continue
            paper_swing_step(closes, opens, dates, today, st)
            st["last_run"] = today
            _save_json(RK_PAPER, PAPER_FILE, st)
        except Exception as e:
            logger.warning(f"paper_swing_loop: {e}")

EVT_MORNING_POINTS = (("m0701", 7, 1), ("m0715", 7, 15), ("m0730", 7, 30), ("m0900", 9, 0), ("m1005", 10, 5))

def _evt_next_morning() -> str:
    """v52: дата ближайшего утра торгов (МСК, будни); ночные новости меряются от вчерашнего закрытия до утренних точек этой даты."""
    t = msk_now()
    d = t.date() if (t.hour < 7 and t.weekday() < 5) else t.date() + timedelta(days=1)
    while d.weekday() >= 5:
        d += timedelta(days=1)
    return d.isoformat()

# ====================== УТРЕННИЙ БРИФИНГ (06:50 и 09:50) ======================
RK_BRIEF = "moex:brief:sent"
BRIEF_FILE = Path("brief_sent.json")

async def _brief_price_ctx(ticker: str):
    """Контекст цены по 15-минуткам: вечер вчера, гэп, ход утром, дневной шум (средний диапазон бара)."""
    figi = MOEX_STOCKS[ticker][0]
    df = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_15_MIN", 150)
    if df is None or len(df) < 20:
        return None
    ts = pd.to_datetime(df["timestamp"], utc=True).dt.tz_convert("Europe/Moscow")
    d = df.assign(day=ts.dt.strftime("%Y-%m-%d"), hm=ts.dt.hour * 60 + ts.dt.minute)
    today = msk_now().strftime("%Y-%m-%d")
    prev_days = [x for x in sorted(d.day.unique()) if x < today]
    if not prev_days:
        return None
    pv, td = d[d.day == prev_days[-1]], d[d.day == today]
    prev_close = float(pv["close"].iloc[-1])
    eve = pv[pv.hm >= 1140]
    eve_ret = (float(eve["close"].iloc[-1]) / float(eve["open"].iloc[0]) - 1) * 100 if len(eve) else None
    last = float(td["close"].iloc[-1]) if len(td) else prev_close
    gap = (float(td["open"].iloc[0]) / prev_close - 1) * 100 if len(td) else None
    mret = (last / float(td["open"].iloc[0]) - 1) * 100 if len(td) else None
    atr = float(((d["high"] - d["low"]) / d["close"] * 100).tail(40).mean())
    return {"prev_close": prev_close, "eve_ret": eve_ret, "gap": gap, "mret": mret, "last": last, "atr_pct": atr, "since_prev": (last / prev_close - 1) * 100}

async def build_morning_briefing(kind: str) -> str:
    """kind: 'pre' (06:50, до утренней сессии) или 'premain' (09:50, перед открытием основной). Наблюдение, не торговый сигнал."""
    now = msk_now()
    p = now.date() - timedelta(days=1)
    while p.weekday() >= 5:
        p -= timedelta(days=1)
    since = datetime(p.year, p.month, p.day, 18, 30, tzinfo=now.tzinfo).timestamp()
    cands: dict = {}
    for s in list(_news_store.values()):
        if s.get("kind") == "price" or s["first_ts"] < since:
            continue
        w = int(s.get("weight", 0))
        if abs(w) < 3:
            continue
        for tk, role in s["tickers"].items():
            if role == "subject" and tk in MOEX_STOCKS:
                b = cands.get(tk)
                if b is None or abs(w) > abs(b["w"]):
                    cands[tk] = {"w": w, "title": s.get("title", ""), "tier": s.get("tier", 3), "cert": s.get("certainty", "")}
    head = "🌅 <b>УТРЕННИЙ БРИФИНГ {}</b> МСК — {}".format("06:50" if kind == "pre" else "09:50",
                                                         "до утренней сессии" if kind == "pre" else "перед открытием основной сессии")
    L = [head]
    drv = ", ".join("%s %+.1f%%" % (a, v["chg1h"]) for a, v in _driver_state.items())
    L.append("Фон (за час): " + (drv if drv else "нет данных"))
    if not cands:
        L.append("\nЗначимых ночных новостей по бумагам (вес ≥3) нет.")
    else:
        bysec: dict = {}
        for tk, c in cands.items():
            bysec.setdefault(MOEX_STOCKS[tk][2], []).append((tk, c["w"]))
        L.append("\n<b>Ночные новости по секторам</b> (сумма весов):")
        for sec, items in sorted(bysec.items(), key=lambda kv: -abs(sum(w for _, w in kv[1]))):
            L.append(f"• {esc(sec)}: {sum(w for _, w in items):+d} ({', '.join(f'{t} {w:+d}' for t, w in items[:5])})")
        top = sorted(cands.items(), key=lambda kv: (-abs(kv[1]["w"]), kv[1]["tier"]))[:6]
        L.append("\n<b>Кандидаты на внимание</b> (по силе новости):")
        for i, (tk, c) in enumerate(top, 1):
            ctx = None
            try:
                ctx = await _brief_price_ctx(tk)
            except Exception:
                pass
            arrow = "↑" if c["w"] > 0 else "↓"
            line = f"{i}. <b>{tk}</b> {arrow} новость {c['w']:+d}/10 (T{c['tier']}): {esc(c['title'][:110])}"
            if ctx:
                dirn = 1 if c["w"] > 0 else -1
                mv, thr = dirn * ctx["since_prev"], max(0.5, 2 * ctx["atr_pct"])
                if mv >= thr:
                    verdict = "цена уже ушла в сторону новости — вероятно, в цене, догонять рискованно"
                elif mv <= -thr:
                    verdict = "цена идёт ПРОТИВ новости — новость не сработала"
                else:
                    verdict = "реакции цены пока нет — кандидат на внимание, ждать подтверждения движением и объёмом"
                parts = [f"цена {ctx['last']:.2f} ({ctx['since_prev']:+.1f}% к вчерашнему закрытию)"]
                if ctx["eve_ret"] is not None:
                    parts.append(f"вечер {ctx['eve_ret']:+.1f}%")
                if ctx["gap"] is not None:
                    parts.append(f"гэп {ctx['gap']:+.1f}%")
                if kind == "premain" and ctx["mret"] is not None:
                    parts.append(f"утро {ctx['mret']:+.1f}%")
                line += f"\n   {', '.join(parts)}; шум бара ≈{ctx['atr_pct']:.2f}%\n   → {verdict}"
            L.append(line)
    L.append("\n⚠️ Наблюдение, не торговый сигнал. По истории (118 дней, 13 бумаг) гэпы и движение первых 30 минут утра не давали "
             "преимущества после издержек; точность таких новостей копится в /events (блок «ночные новости → утро»).")
    return "\n".join(L)[:3900]

async def morning_briefing_loop(app) -> None:
    while True:
        await asyncio.sleep(30)
        try:
            _update_heartbeat("morning_brief")
            now = msk_now()
            if now.weekday() >= 5 or not is_trading_day_moex():
                continue
            slot = "pre" if (now.hour, now.minute) in ((6, 50), (6, 51)) else ("premain" if (now.hour, now.minute) in ((9, 50), (9, 51)) else None)
            if not slot:
                continue
            sent = _load_json(RK_BRIEF, BRIEF_FILE, {})
            key = f"{now.date().isoformat()}|{slot}"
            if not isinstance(sent, dict) or sent.get(key):
                continue
            text = await build_morning_briefing(slot)
            for chat_id in SCANNER_CHAT_IDS:
                try:
                    await app.bot.send_message(chat_id, text, parse_mode="HTML", disable_web_page_preview=True)
                except Exception as e:
                    logger.warning(f"morning briefing -> {chat_id}: {e}")
            sent = {k: v for k, v in sent.items() if k >= (now.date() - timedelta(days=5)).isoformat()}
            sent[key] = 1
            _save_json(RK_BRIEF, BRIEF_FILE, sent)
        except Exception as e:
            logger.warning(f"morning_briefing_loop: {e}")

def _evt_flush(q: dict) -> None:
    r = q["r"]
    _rpush_log(RK_NEWS_EVT, {"ts": datetime.now(timezone.utc).isoformat(timespec="seconds"), "ticker": q["ticker"], "event": q["event"],
                             "kind": q.get("kind", ""), "w": q["w"], "tier": q.get("tier", 3), "cert": q.get("cert", ""), "ns": q.get("ns", 1),
                             "lag": q.get("lag_min", 0), **{"r" + k: v for k, v in r.items()}}, max_len=20000)

async def news_event_study_loop(app) -> None:
    """v45: измеритель. Для каждого сюжета с компанией фиксируем цену при обнаружении и считаем СЫРУЮ доходность через
    15м/1ч/4ч/сутки (только в торговые часы). Направление и вычет фона делаются в отчёте /events, а не здесь."""
    while True:
        await asyncio.sleep(120)
        try:
            _update_heartbeat("news_event_study")
            now, keep = time.time(), []
            trading = get_session_phase().get("trade")
            for q in _evt_queue:
                info = MOEX_STOCKS.get(q["ticker"])
                age = now - q["t0"]
                if not info or age > (100 if q.get("night") else 27) * 3600:
                    if info and q["r"]:
                        _evt_flush(q)
                    continue
                if q.get("night"):                       # v52: ночная новость - база = последняя цена (вчерашнее закрытие), точки = утро следующего дня
                    if q["p0"] is None:
                        p = await fetch_last_price_tinkoff(info[0])
                        if p:
                            q["p0"] = p
                        keep.append(q)
                        continue
                    _nm = msk_now()
                    _td = _nm.date().isoformat()
                    if _td > q.get("mdate", "") or (_td == q.get("mdate", "") and (_nm.hour, _nm.minute) >= (10, 40)) \
                            or all(k in q["r"] for k, _h, _m in EVT_MORNING_POINTS):
                        if q["r"]:
                            _evt_flush(q)
                        continue
                    if _td == q.get("mdate", "") and trading:
                        for _k, _h, _m in EVT_MORNING_POINTS:
                            if _k in q["r"]:
                                continue
                            if 0 <= (_nm.hour * 60 + _nm.minute) - (_h * 60 + _m) <= 25:
                                p = await fetch_last_price_tinkoff(info[0])
                                if p:
                                    q["r"][_k] = round((p / q["p0"] - 1) * 100, 4)
                                break
                    keep.append(q)
                    continue
                if not trading:
                    keep.append(q)
                    continue
                if q["p0"] is None:
                    p = await fetch_last_price_tinkoff(info[0])
                    if p:
                        q["p0"] = p
                    keep.append(q)
                    continue
                need = [str(h) for h in EVT_HORIZONS_MIN if str(h) not in q["r"] and h * 60 <= age <= h * 60 + 1800]
                if "1440" not in q["r"] and 22 * 3600 <= age <= 26 * 3600:
                    need.append("1440")
                if need:
                    p = await fetch_last_price_tinkoff(info[0])
                    if p:
                        for k in need:
                            q["r"][k] = round((p / q["p0"] - 1) * 100, 4)
                if "1440" in q["r"]:
                    _evt_flush(q)
                    continue
                keep.append(q)
            _evt_queue[:] = keep
        except Exception as e:
            logger.warning(f"news_event_study_loop: {e}")

def news_events_text() -> str:
    ev = _lrange_log(RK_NEWS_EVT, 20000)
    if not ev:
        return "📊 Журнал событий пока пуст. Копится: цена при обнаружении новости и через 15м/1ч/4ч/сутки (только в торговые часы)."
    def col(k):
        return [(e, float(e["r" + k])) for e in ev if e.get("r" + k) is not None]
    def stat(xs):
        n = len(xs); m = sum(xs) / n
        sd = (sum((x - m) ** 2 for x in xs) / (n - 1)) ** 0.5 if n > 1 else 0.0
        return n, m, (m / (sd / n ** 0.5) if sd > 0 else 0.0)
    lags = sorted(float(e.get("lag", 0)) for e in ev)
    L = [f"📊 <b>Event study</b>: событий {len(ev)}; задержка бота после публикации (медиана) {lags[len(lags) // 2]:.0f} мин",
         "Доходность в сторону новости, за вычетом фона (нейтральные события). t>2 - стоит внимания, n<30 - шум."]
    for k, lab in (("15", "15м"), ("60", "1ч"), ("240", "4ч"), ("1440", "сутки"), ("m0701", "ночь→07:01"), ("m0715", "ночь→07:15"),
                   ("m0730", "ночь→07:30"), ("m0900", "ночь→09:00"), ("m1005", "ночь→10:05")):
        rows = col(k)
        base = [v for e, v in rows if e.get("w", 0) == 0]
        bm = sum(base) / len(base) if len(base) >= 10 else 0.0
        parts = []
        for name, cond in (("позитив", lambda w: w >= 3), ("негатив", lambda w: w <= -3)):
            xs = [(1 if e["w"] > 0 else -1) * (v - bm) for e, v in rows if cond(e.get("w", 0))]
            if len(xs) >= 5:
                n, m, t = stat(xs)
                parts.append(f"{name} n={n} {m:+.2f}% t={t:+.1f}")
        if parts:
            L.append(f"• {lab} (фон {bm:+.2f}%, n={len(rows)}): " + "; ".join(parts))
    by: dict = {}
    for e, v in col("60"):
        if e.get("w", 0) != 0:
            by.setdefault(e.get("event", "?"), []).append((1 if e["w"] > 0 else -1) * v)
    top = sorted(by.items(), key=lambda kv: -len(kv[1]))[:6]
    if top:
        L.append("По типам (1ч, без вычета фона):")
        for name, xs in top:
            if len(xs) >= 5:
                n, m, t = stat(xs)
                L.append(f"  {_htmlmod.escape(str(name))}: n={n} {m:+.2f}% t={t:+.1f}")
    return "\n".join(L)[:3900]

def news_reaction_stats() -> dict:
    agg: dict = {}
    for e in _lrange_log(RK_NEWS_REACT, 600):
        a = agg.setdefault(e.get("event", "?"), {"n": 0, "s30": 0.0, "s60": 0.0, "up": 0})
        a["n"] += 1
        a["s30"] += float(e.get("m30", 0))
        a["s60"] += float(e.get("m60", 0))
        a["up"] += 1 if float(e.get("m60", 0)) > 0.1 else 0
    return {ev: {"n": a["n"], "avg30": a["s30"] / a["n"], "avg60": a["s60"] / a["n"], "hit": a["up"] / a["n"]} for ev, a in agg.items()}

# ───────── здоровье и диагностика ─────────
def _ago(ts: float) -> str:
    if not ts:
        return "никогда"
    m = (time.time() - ts) / 60
    return f"{m:.0f} мин назад" if m < 120 else f"{m / 60:.1f} ч назад"

def news_health_alerts() -> list[str]:
    now, out = time.time(), []
    if not get_session_phase().get("trade") or msk_now().weekday() >= 5:
        return out
    for src in news_sources():
        h = _news_health.get(src["id"])
        if not h or src["tier"] > 1:
            continue
        if h["fail"] >= 5:
            out.append(f"🟠 <b>Источник новостей недоступен:</b> {src['id']} ({h['fail']} сбоев подряд, {h['err']})")
        elif src["type"] == "wire" and h["last_item_ts"] and now - h["last_item_ts"] > 3 * 3600:
            out.append(f"🟠 <b>Источник «молчит»:</b> {src['id']} - последняя новость {_ago(h['last_item_ts'])}, хотя лента отвечает")
    if _ingest_state["last_ok"] and now - _ingest_state["last_ok"] > 600:
        out.append("🔴 <b>Новостной цикл не завершался 10+ минут</b>")
    if _ingest_state["cycles"] > 10 and _ingest_state["last_new_ts"] and now - _ingest_state["last_new_ts"] > 30 * 60:
        out.append("🟠 <b>За 30 минут не появилось ни одной новой новости</b> - ленты могут не обновляться")
    return out

def news_status_text() -> str:
    now = time.time()
    L = [f"📰 <b>Новостной движок v2</b>: в базе {len(_news_store)} сюжетов, новых за последний цикл {_ingest_state['new_last']}, "
         f"цикл {_ago(_ingest_state['last_ok'])}, ИИ-проверок за час {len(_llm_calls)}"]
    for src in sorted(news_sources(), key=lambda s: (s["tier"], s["id"])):
        h = _news_health.get(src["id"])
        if not h:
            L.append(f"⚪ {_htmlmod.escape(src['id'])} (T{src['tier']}) - ещё не опрашивался")
            continue
        ok = h["fail"] == 0
        newest = f", последняя новость {_ago(h['last_item_ts'])}" if h["last_item_ts"] else ""
        L.append(f"{'✅' if ok else '⚠️'} {_htmlmod.escape(src['id'])} (T{src['tier']}, {src['type']}){newest}"
                 + ("" if ok else f" - сбоев {h['fail']}: {_htmlmod.escape(h['err'])}"))
    dead = [u for u, v in _RSS_DEAD.items() if v[0] > now]
    if dead:
        L.append(f"\n⏸ Временно отключены (пропускаются): {len(dead)}")
    return "\n".join(L)[:3900]

def news_item_line(it: dict) -> str:
    tag = {"subject": "🔵 про компанию", "related": "🟣 дочерняя/связанная", "person": "🟤 упомянут руководитель", "mention": "⚪ упомянута в тексте",
           "sector": "⚪ сектор"}.get(it.get("role"), "⚪")
    cert = {"fact": "факт", "rumor": "слух", "opinion": "мнение", "mixed": "неоднозначно", "conflict": "правила и ИИ разошлись"}.get(it.get("certainty"), it.get("certainty", ""))
    w = it.get("weight", 0)
    ico = "🟢" if w > 0 else ("🔴" if w < 0 else "⚪")
    llm = it.get("llm")
    extra = f"; ИИ: {llm['kind']}/{llm['direction']}/{llm['confidence']}%" if llm else ""
    mv = "; ⚠️ цена уже двигалась" if it.get("price_move") else ""
    return (f"{ico} <b>{w:+d}</b> «{_htmlmod.escape(it.get('event', ''))}» - {tag}, {it.get('stage', '')}/{cert}; "
            f"источников {it.get('n_sources', 1)} (T{it.get('source_tier', 3)}){' ⚠️ не подтверждено' if it.get('unconfirmed') else ''}{extra}{mv}\n"
            f"   {_htmlmod.escape(it.get('title', '')[:140])}  <i>({it.get('age_min', 0):.0f} мин)</i>")

def news_audit_text() -> str:
    if not _news_dropped:
        return "🗑 Отброшенных записей пока нет."
    from collections import Counter as _Cnt
    rows = list(_news_dropped)
    cnt = _Cnt((r[1], r[3]) for r in rows)
    L = [f"🗑 <b>Что отбросил фильтр</b> (последние {len(rows)}): " + "; ".join(f"{_htmlmod.escape(s)} - {n}× «{_htmlmod.escape(r)}»" for (r, s), n in cnt.most_common(6))]
    other = [r for r in rows if "cbr.ru" not in r[3]][-12:][::-1]
    if other:
        L.append("\n<b>Без cbr.ru (последние):</b>")
        for ts, reason, title, srcid in other:
            L.append(f"• {_htmlmod.escape(reason)} [{_htmlmod.escape(srcid)}]: {_htmlmod.escape(title)}")
    return "\n".join(L)[:3900]

def news_stats_text() -> str:
    agg = news_reaction_stats()
    if not agg:
        return "📊 Статистики реакций пока нет (копится: цена фиксируется через 30 и 60 минут после сильной новости)."
    L = ["📊 <b>Реакция цены на типы событий</b> (в пользу ожидаемого направления; hit = доля >+0.1% за 60 мин)"]
    for ev, a in sorted(agg.items(), key=lambda kv: -kv[1]["n"])[:15]:
        mult = event_multiplier(ev)
        L.append(f"• {_htmlmod.escape(ev)}: n={a['n']}, 30м {a['avg30']:+.2f}%, 60м {a['avg60']:+.2f}%, hit {a['hit'] * 100:.0f}%"
                 + (f" → вес ×{mult:g}" if mult != 1.0 else ""))
    return "\n".join(L)[:3900]

@admin_only
async def cmd_newsstatus(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(news_status_text(), parse_mode="HTML")

@admin_only
async def cmd_newsaudit(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(news_audit_text(), parse_mode="HTML")

@admin_only
async def cmd_newsretry(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Сбросить все паузы источников и сразу опросить их заново; показать, кто и почему не отвечает."""
    _RSS_DEAD.clear(); _RSS_CACHE.clear(); _TG_CACHE.clear()
    await update.message.reply_text("🔄 Сбросил паузы, опрашиваю все источники...")
    try:
        n = await news_ingest_cycle()
    except Exception as e:
        await update.message.reply_text(f"Ошибка опроса: {str(e)[:200]}")
        return
    bad = [l for l in news_status_text().split("\n") if l.startswith("⚠️")]
    head = f"Готово: новых новостей {n}. Проблемных источников: {len(bad)}."
    await update.message.reply_text(head + ("\n" + "\n".join(bad) if bad else " Все отвечают."), parse_mode="HTML", disable_web_page_preview=True)

@admin_only
async def cmd_newsstats(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(news_stats_text(), parse_mode="HTML")

@admin_only
async def cmd_events(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(news_events_text(), parse_mode="HTML")

@admin_only
async def cmd_morning(update: Update, context: ContextTypes.DEFAULT_TYPE):
    kind = "pre" if msk_now().hour < 9 else "premain"
    await update.message.reply_text(await build_morning_briefing(kind), parse_mode="HTML", disable_web_page_preview=True)

@admin_only
async def cmd_paper(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(paper_swing_text(), parse_mode="HTML")

def news_tags(it: dict) -> str:
    """Метки для строки новости в промпте ИИ: тип, стадия, достоверность, подтверждение - чтобы ИИ не принимал слух за факт,
    а пересказ движения цены за причину."""
    if not it.get("story_id"):
        return ""
    if it.get("kind") == "price":
        return " [пересказ движения цены - это следствие, а не причина; не считай подтверждением]"
    cert = {"fact": "факт", "rumor": "СЛУХ", "opinion": "МНЕНИЕ", "mixed": "неоднозначно", "conflict": "спорно"}.get(it.get("certainty"), "")
    stage = {"decision": "решено", "recommendation": "рекомендовано", "proposal": "предложено", "plan": "планируется", "rumor": "слух"}.get(it.get("stage"), "")
    parts = [p for p in (cert,) if p]
    if it.get("event") and it["event"] != "новость":
        parts.append(f"событие «{it['event']}»" + (f" ({stage})" if stage else ""))
    parts.append(f"источников {it.get('n_sources', 1)}, тир {it.get('source_tier', 3)}" + (", НЕ ПОДТВЕРЖДЕНО" if it.get("unconfirmed") else ""))
    role = {"person": "упомянут только руководитель", "mention": "компания упомянута вскользь", "related": "про дочернюю/связанную структуру"}.get(it.get("role"))
    if role:
        parts.append(role)
    return " [" + "; ".join(parts) + "]"


async def _fetch_russian_news_legacy(ticker: str = "", sector: str = "") -> list[dict]:
    """Прежняя реализация (подстроки по каждому тикеру). Используется как откат: news_engine_v2 = 0."""
    cache_key = f"news_{ticker}_{sector}"
    now = time.time()
    if cache_key in _news_cache and now - _news_cache[cache_key]["ts"] < NEWS_CACHE_TTL:
        return _news_cache[cache_key]["items"]

    company_name = ""
    company_markers: set[str] = set()
    if ticker and ticker.upper() in MOEX_STOCKS:
        entry = MOEX_STOCKS[ticker.upper()]
        _, company_name, _, *rest = entry
        company_markers = rest[0] if rest else set()

    specific_words: set[str] = set()
    generic_words:  set[str] = set()

    if ticker:
        specific_words.add(ticker.lower())

    if company_markers:
        specific_words.update(company_markers)
    elif company_name:
        
        GENERIC_NAME_PARTS = {
            "груп", "групп", "банк", "нефт", "газ", "энерг", "холд",
            "корп", "акци", "инвест", "финанс", "капит", "фонд",
        }
        for w in company_name.lower().split():
            if len(w) > 4 and not any(g in w for g in GENERIC_NAME_PARTS):
                specific_words.add(w)

    generic_words.update([
        "дивиденд", "байбек", "buyback", "обратный выкуп",
        "допэмиссия", "spo", "санкции", "прибыль", "выручка", "убыток",
    ])
    if sector and sector in SECTOR_KEYWORDS:
        generic_words.update(SECTOR_KEYWORDS[sector])

    all_search_words = specific_words | generic_words

    raw_items: list[dict] = []
    now_dt = datetime.now(timezone.utc)

    session = _get_http_session()
    headers = {"User-Agent": "Mozilla/5.0 (compatible; MOEXBot/1.0)"}
    tasks = [_fetch_rss(session, url, headers) for url in RUSSIAN_NEWS_RSS]
    results = await asyncio.gather(*tasks, return_exceptions=True)

    for url, result in zip(RUSSIAN_NEWS_RSS, results):
        if isinstance(result, Exception) or not result:
            continue
        for item in result:
            title = item.get("title", "").strip()
            if not title:
                continue

            title_lower = title.lower()
            # 🟢 Раньше военные стоп-слова резали ЛЮБОЙ заголовок безусловно,
            # даже если в нём явно упоминается сама компания. Из-за этого
            # новости вида "Склад Ozon подвергся атаке дрона" отбрасывались
            # тут же ("дрон"/"взрыв"/"обстрел" в списке стоп-слов) - хотя
            # атака на инфраструктуру САМОЙ компании это ровно то, что этот
            # источник должен ловить, а не общий репортаж с фронта, для
            # отсева которого стоп-слова и придуманы. Теперь стоп-слова не
            # режут заголовок, если в нём есть упоминание именно этой компании.
            mentions_company = bool(specific_words) and any(_search_word_in_text(w, title_lower) for w in specific_words)
            if any(sw in title_lower for sw in MILITARY_GEO_STOPWORDS) and not mentions_company:
                continue

            if any(sw in title_lower for sw in OFFTOPIC_STOPWORDS):
                continue

            full    = (title + " " + item.get("desc", "")).lower()
            matched = [w for w in all_search_words if _search_word_in_text(w, full)]
            if not matched:
                continue

            is_specific = (
                _word_match(ticker, title) or
                any(_marker_match(m, title) for m in company_markers)
            )

            other_mentions = False
            for other_tk, other_entry in MOEX_STOCKS.items():
                if other_tk == ticker:
                    continue
                _, other_name, _, *other_rest = other_entry
                other_markers = other_rest[0] if other_rest else set()

                other_found = (
                    _word_match(other_tk, title) or
                    any(_marker_match(m, title) for m in other_markers) or
                    (len(other_name) > 5 and other_name.lower() in title.lower())
                )
                if not other_found:
                    continue

                our_found = (
                    _word_match(ticker, title) or
                    any(_marker_match(m, title) for m in company_markers)
                )
                if not our_found:
                    other_mentions = True
                    break

            if not other_mentions:
                if "софтлайн" in title.lower() or "sofl" in title.lower():
                    if not (_word_match(ticker, title) or
                            any(_marker_match(m, title) for m in company_markers)):
                        other_mentions = True

            if other_mentions:
                is_specific = False

            # 🟢 Раньше is_sector_relevant считался ПОСЛЕ этой проверки, и
            # новость, которая совпала только по секторному слову (не по
            # тикеру/названию компании), выбрасывалась здесь безусловно -
            # логика ниже (is_sector_relevant), написанная специально для
            # "не про компанию, но про её сектор - не выбрасывать, просто
            # понизить вес", была физически недостижима для таких новостей.
            # Пример: "спрос на золото в РФ упал" для PLZL - совпадает
            # только по слову "золото" (не по "Полюс"/тикеру), раньше
            # отбрасывалось здесь и ИИ его вообще не видел.
            is_sector_relevant = bool(
                sector and sector in SECTOR_KEYWORDS and
                any(_search_word_in_text(kw, full) for kw in SECTOR_KEYWORDS[sector])
            )

            only_generic_matched = all(w in generic_words for w in matched)
            if only_generic_matched and not is_specific and not is_sector_relevant:
                continue

            cls = classify_news_item(title)

            if cls["is_fact"] and cls["weight"] != 0 and not is_specific and not is_sector_relevant:
                cls = {**cls, "weight": 0, "is_fact": False}

            if cls["is_corporate"] and cls["is_fact"] and not is_specific:
                continue

            # 🟢 Значимый факт именно про эту компанию (не сектор, не шум) -
            # сохраняем со сроком действия из EVENT_DURATION_DAYS, чтобы он
            # продолжал учитываться в анализе после того, как сама новость
            # выпадет из короткого окна NEWS_MAX_AGE_MINUTES.
            if ticker and is_specific and cls["is_fact"] and cls["weight"] != 0:
                _save_ticker_fact(ticker, cls["event"], cls["weight"], title, item.get("desc", ""))

            pub_str = item.get("pub", "")
            news_age_min = 0
            try:
                pub_dt = parsedate_to_datetime(pub_str)
                if pub_dt.tzinfo is None:
                    pub_dt = pub_dt.replace(tzinfo=timezone.utc)
                news_age_min = (now_dt - pub_dt).total_seconds() / 60
            except Exception:
                pass

            source_domain = url.split("/")[2] if "/" in url else url
            raw_items.append({
                "title": title[:200], "link": item.get("link", ""),
                "pub": pub_str, "source": source_domain,
                "desc": item.get("desc", "")[:300],  # для news_display_text (title бывает одними хэштегами)
                "source_tier": RSS_SOURCE_TIER.get(source_domain, 2),
                "is_specific": is_specific, "is_fact": cls["is_fact"],
                "is_opinion": cls["is_opinion"], "is_corporate": cls.get("is_corporate", False),
                "event": cls["event"], "weight": cls["weight"],
                "matched": [w for w in matched if w in specific_words][:3] or matched[:3],
                "age_min": round(news_age_min, 0),
                "effective_weight": cls["weight"] if news_age_min <= NEWS_MAX_AGE_MINUTES else 0,
            })

    # Быстрая точная проверка по event_key (ticker+тип события) - ловит явные
    # повторы того же классифицированного события мгновенно, без сравнения
    # текста. Затем похожесть заголовков ловит перефразированные дубли,
    # которые event_key не поймал (разные event либо event вообще не задан).
    seen_events, deduped_by_event = set(), []
    for it in raw_items:
        event_key = f"{ticker}_{it.get('event', '')}" if it.get("event") else ""
        if event_key and event_key in seen_events:
            continue
        if event_key:
            seen_events.add(event_key)
        deduped_by_event.append(it)
    unique = _dedup_news_items(deduped_by_event)

    def sort_key(x):
        freshness = 0 if x["age_min"] <= 30 else (1 if x["age_min"] <= 120 else 2)
        if x["is_corporate"] and x["is_fact"]:
            return (freshness, -abs(x["weight"]))
        if x["is_fact"]:
            return (freshness + 1, -abs(x["weight"]))
        if x["is_specific"] and not x["is_opinion"]:
            return (freshness + 2, 0)
        return (5, 0)

    unique.sort(key=sort_key)
    unique = unique[:10]
    _news_cache[cache_key] = {"items": unique, "ts": now}
    return unique

async def fetch_market_news() -> list[dict]:
    return await fetch_russian_news()


async def fetch_macro_news() -> list[dict]:
    """
    Загружает макро-новости уровня 'весь рынок MOEX' - ставка ЦБ, курс рубля,
    санкции общего характера, глобальные геополитические события (MACRO_KEYWORDS).

    ВАЖНО: раньше эта функция была алиасом на fetch_russian_news() без
    тикера и без сектора - то есть искала по ВСЕМ компаниям сразу общими
    словами типа "дивиденд"/"убыток"/"прибыль", и то, что находилось про
    СОВСЕМ ДРУГУЮ компанию, помечалось как "макро" и утекало в ИИ-промпт
    для текущего анализируемого тикера. Теперь фильтруется строго по
    MACRO_KEYWORDS (ставка ЦБ, рубль, санкции, ФРС/ЕЦБ) - без привязки к
    конкретной компании, поэтому и не может быть спутана с конкретной акцией.
    """
    cache_key = "macro_news"
    now = time.time()
    if cache_key in _news_cache and now - _news_cache[cache_key]["ts"] < NEWS_CACHE_TTL:
        return _news_cache[cache_key]["items"]

    session = _get_http_session()
    headers = {"User-Agent": "Mozilla/5.0 (compatible; MOEXBot/1.0)"}
    now_dt  = datetime.now(timezone.utc)

    all_sources = RUSSIAN_NEWS_RSS + COMMODITY_NEWS_RSS
    tasks   = [_fetch_rss(session, url, headers) for url in all_sources]
    results = await asyncio.gather(*tasks, return_exceptions=True)

    raw: list[dict] = []
    for url, result in zip(all_sources, results):
        if isinstance(result, Exception) or not result:
            continue
        for item in result:
            title = item.get("title", "").strip()
            if not title:
                continue
            title_lower = title.lower()
            if any(sw in title_lower for sw in MILITARY_GEO_STOPWORDS):
                if not any(mk in title_lower for mk in
                          ("военная эскалация", "мобилизация", "военное положение")):
                    continue

            if any(sw in title_lower for sw in OFFTOPIC_STOPWORDS):
                continue

            full    = (title + " " + item.get("desc", "")).lower()
            matched = [kw for kw in MACRO_KEYWORDS if kw in full]
            if not matched:
                continue

            news_age_min = 0
            pub_str = item.get("pub", "")
            try:
                pub_dt = parsedate_to_datetime(pub_str)
                if pub_dt.tzinfo is None:
                    pub_dt = pub_dt.replace(tzinfo=timezone.utc)
                news_age_min = (now_dt - pub_dt).total_seconds() / 60
            except Exception:
                pass

            if news_age_min > NEWS_MAX_AGE_MINUTES:
                continue

            source_domain = url.split("/")[2] if "/" in url else url
            raw.append({
                "title":    title[:200],
                "link":     item.get("link", ""),
                "pub":      pub_str,
                "source":   source_domain,
                "desc":     item.get("desc", "")[:300],
                "matched":  matched[:3],
                "age_min":  round(news_age_min, 0),
                "is_macro": True,
            })

    unique = _dedup_news_items(raw)

    unique.sort(key=lambda x: x["age_min"])
    unique = unique[:3]

    _news_cache[cache_key] = {"items": unique, "ts": now}
    return unique

async def fetch_commodity_news(sector: str) -> list[dict]:
    """
    Загружает мировые сырьевые новости для указанного сектора.
    Работает только для секторов из COMMODITY_SECTORS.
    Возвращает до 5 свежих релевантных новостей на английском.
    """
    if sector not in COMMODITY_SECTORS:
        return []

    cache_key = f"commodity_{sector}"
    now = time.time()
    if cache_key in _news_cache and now - _news_cache[cache_key]["ts"] < NEWS_CACHE_TTL:
        return _news_cache[cache_key]["items"]

    keywords = COMMODITY_SECTOR_MAP.get(sector, [])
    if not keywords:
        return []

    session  = _get_http_session()
    headers  = {"User-Agent": "Mozilla/5.0 (compatible; MOEXBot/1.0)"}
    now_dt   = datetime.now(timezone.utc)

    tasks   = [_fetch_rss(session, url, headers) for url in COMMODITY_NEWS_RSS]
    results = await asyncio.gather(*tasks, return_exceptions=True)

    raw: list[dict] = []
    for url, result in zip(COMMODITY_NEWS_RSS, results):
        if isinstance(result, Exception) or not result:
            continue
        for item in result:
            title = item.get("title", "").strip()
            if not title:
                continue
            full  = (title + " " + item.get("desc", "")).lower()
            matched = [kw for kw in keywords if kw in full]
            if not matched:
                continue

            news_age_min = 0
            pub_str = item.get("pub", "")
            try:
                pub_dt = parsedate_to_datetime(pub_str)
                if pub_dt.tzinfo is None:
                    pub_dt = pub_dt.replace(tzinfo=timezone.utc)
                news_age_min = (now_dt - pub_dt).total_seconds() / 60
            except Exception:
                pass

            if news_age_min > NEWS_MAX_AGE_MINUTES:
                continue

            source_domain = url.split("/")[2] if "/" in url else url
            raw.append({
                "title":    title[:200],
                "link":     item.get("link", ""),
                "pub":      pub_str,
                "source":   source_domain,
                "desc":     item.get("desc", "")[:300],
                "matched":  matched[:3],
                "age_min":  round(news_age_min, 0),
                "is_commodity": True,
            })

    unique = _dedup_news_items(raw)

    unique.sort(key=lambda x: x["age_min"])
    unique = unique[:5]

    _news_cache[cache_key] = {"items": unique, "ts": now}
    return unique

async def fetch_sector_news(sector: str) -> list[dict]:
    """
    Загружает секторальные регуляторные/макро новости для нефинансовых
    секторов (банки, IT, ритейл, телеком, медицина, транспорт,
    девелопмент) через русскоязычные источники (RUSSIAN_NEWS_RSS) -
    в отличие от fetch_commodity_news, которая использует англоязычные
    commodity-издания и не годится для регуляторики ЦБ/санкций/потребрынка.
    Возвращает до 5 свежих релевантных новостей.
    """
    if sector not in SECTOR_NEWS_SECTORS:
        return []

    cache_key = f"sectornews_{sector}"
    now = time.time()
    if cache_key in _news_cache and now - _news_cache[cache_key]["ts"] < NEWS_CACHE_TTL:
        return _news_cache[cache_key]["items"]

    keywords = SECTOR_NEWS_MAP.get(sector, [])
    if not keywords:
        return []

    session  = _get_http_session()
    headers  = {"User-Agent": "Mozilla/5.0 (compatible; MOEXBot/1.0)"}
    now_dt   = datetime.now(timezone.utc)

    tasks   = [_fetch_rss(session, url, headers) for url in RUSSIAN_NEWS_RSS]
    results = await asyncio.gather(*tasks, return_exceptions=True)

    raw: list[dict] = []
    for url, result in zip(RUSSIAN_NEWS_RSS, results):
        if isinstance(result, Exception) or not result:
            continue
        for item in result:
            title = item.get("title", "").strip()
            if not title:
                continue

            title_lower = title.lower()
            # 🟢 Та же логика, что в fetch_russian_news: атака на инфраструктуру
            # СЕКТОРА (склад, завод, НПЗ) - это ровно то, что этот источник
            # должен ловить для секторальных модификаторов, а не общий
            # репортаж с фронта. Не режем, если заголовок совпадает по
            # ключевым словам этого сектора.
            full_check = (title_lower + " " + item.get("desc", "").lower())
            mentions_sector = any(kw in full_check for kw in keywords)
            if any(sw in title_lower for sw in MILITARY_GEO_STOPWORDS) and not mentions_sector:
                continue
            if any(sw in title_lower for sw in OFFTOPIC_STOPWORDS):
                continue

            full    = (title + " " + item.get("desc", "")).lower()
            matched = [kw for kw in keywords if kw in full]
            if not matched:
                continue

            news_age_min = 0
            pub_str = item.get("pub", "")
            try:
                pub_dt = parsedate_to_datetime(pub_str)
                if pub_dt.tzinfo is None:
                    pub_dt = pub_dt.replace(tzinfo=timezone.utc)
                news_age_min = (now_dt - pub_dt).total_seconds() / 60
            except Exception:
                pass

            if news_age_min > SECTOR_MODIFIER_DEFAULT_DAYS * 24 * 60:
                continue

            source_domain = url.split("/")[2] if "/" in url else url
            raw.append({
                "title":    title[:200],
                "link":     item.get("link", ""),
                "pub":      pub_str,
                "source":   source_domain,
                "desc":     item.get("desc", "")[:300],
                "matched":  matched[:3],
                "age_min":  round(news_age_min, 0),
                "is_sector_news": True,
            })

    unique = _dedup_news_items(raw)

    unique.sort(key=lambda x: x["age_min"])
    unique = unique[:5]

    _news_cache[cache_key] = {"items": unique, "ts": now}
    return unique

SECTOR_MODIFIER_DEFAULT_DAYS = 3  
                                  
def _load_sector_modifiers() -> dict[str, dict]:
    """Читает все активные секторальные модификаторы из Redis, отфильтровывая
    протухшие по expires_at на лету."""
    r = _get_redis()
    if not r:
        return {}
    try:
        raw_map = r.hgetall(RK_SECTOR_MODIFIERS)
    except Exception as e:
        logger.warning(f"_load_sector_modifiers hgetall: {e}")
        return {}

    now = time.time()
    result = {}
    expired_keys = []
    for sector, raw in raw_map.items():
        try:
            mod = json.loads(raw)
            if mod.get("expires_at", 0) > now:
                result[sector] = mod
            else:
                expired_keys.append(sector)
        except Exception:
            expired_keys.append(sector)

    if expired_keys:
        try:
            r.hdel(RK_SECTOR_MODIFIERS, *expired_keys)
        except Exception:
            pass

    return result

def _set_sector_modifier(sector: str, direction: str, strength: int,
                          reason: str, days: float = SECTOR_MODIFIER_DEFAULT_DAYS) -> None:
    """Сохраняет секторальный модификатор с истечением срока.

    Слияние с уже активным (раньше каждая новая новость молча перезаписывала сектор):
    - neutral не пишется вообще (раньше гасил сильный бычий/медвежий фактор);
    - противоположное направление слабее текущего - игнорируется;
    - то же направление - сила берётся максимальная, срок продлевается."""
    if direction not in ("bullish", "bearish"):
        return
    r = _get_redis()
    if not r:
        return
    try:
        now = time.time()
        expires = now + days * 86400
        existing = None
        try:
            raw = r.hget(RK_SECTOR_MODIFIERS, sector)
            if raw:
                existing = json.loads(raw)
        except Exception:
            existing = None
        if existing and existing.get("expires_at", 0) > now:
            old_dir, old_str = existing.get("direction"), existing.get("strength", 0)
            if old_dir != direction and strength < old_str:
                logger.info(f"Sector modifier skip: {sector} {direction}({strength}) слабее активного {old_dir}({old_str})")
                return
            if old_dir == direction:
                expires = max(expires, existing.get("expires_at", 0))
                if strength < old_str:
                    strength, reason = old_str, existing.get("reason", reason)
        mod = {
            "direction":   direction,
            "strength":    strength,
            "reason":      reason,
            "set_at":      now,
            "expires_at":  expires,
        }
        r.hset(RK_SECTOR_MODIFIERS, sector, json.dumps(mod, ensure_ascii=False))
        logger.info(f"Sector modifier set: {sector} -> {direction} (strength={strength}, "
                   f"days={days}): {reason}")
    except Exception as e:
        logger.warning(f"_set_sector_modifier {sector}: {e}")

async def classify_geopolitical_impact(title: str, source_context: str = "") -> dict | None:
    """
    AI-оценка влияния новости на предопределённые сектора.
    Сектора определяются через tag_sectors_by_text (ключевые слова),
    AI только оценивает направление и силу влияния.
    Возвращает None если нет подходящего сектора или новость незначима.
    """
    if not get_ai_enabled():
        return None
    if not gemini_model and not groq_client and not openrouter_client:
        return None

    # Сначала определяем сектора по ключевым словам (без AI)
    text_for_tagging = title + " " + source_context
    sectors = tag_sectors_by_text(text_for_tagging)
    if not sectors:
        return None

    sectors_str = ", ".join(sectors)
    prompt = f"""Ты аналитик российского фондового рынка (MOEX). Оцени влияние новости на указанные сектора.

НОВОСТЬ: "{title}"
{f'КОНТЕКСТ: {source_context}' if source_context else ''}

ЗАТРОНУТЫЕ СЕКТОРА (определены по ключевым словам, могут быть неточны): {sectors_str}

Для КАЖДОГО сектора из списка отдельно определи направление: одно событие бывает бычьим для одного
сектора и медвежьим для другого (рост ключевой ставки - плюс банкам, минус девелоперам).
Если для сектора влияние неочевидно или ключевое слово совпало случайно - НЕ включай его.
Если новость незначительна или шум - верни "significant": false.
Используй только факты из заголовка и контекста, ничего не выдумывай.

Ответь СТРОГО JSON:
{{"significant": true/false, "days_relevant": 3, "impacts": [{{"sector": "банки", "direction": "bullish/bearish/neutral", "strength": 5, "reason_ru": "кратко"}}]}}"""

    try:
        loop = asyncio.get_event_loop()
        await _ai_rate_limiter.acquire()
        raw  = await loop.run_in_executor(None, lambda: _gemini_call(prompt))
        if not raw:
            return None
        m = re.search(r'\{.*\}', raw, re.DOTALL)
        if not m:
            return None
        obj = json.loads(m.group(0))
        if not obj.get("significant"):
            return None

        days = max(1, min(7, float(obj.get("days_relevant", SECTOR_MODIFIER_DEFAULT_DAYS))))

        per_sector: dict[str, dict] = {}
        for imp in obj.get("impacts", []) or []:
            sec = str(imp.get("sector", "")).strip()
            d = str(imp.get("direction", "")).strip().lower()
            if sec not in sectors or d not in ("bullish", "bearish", "neutral"):
                continue  # сектор не из найденных по тексту - не принимаем
            per_sector[sec] = {
                "direction": d,
                "strength": max(1, min(10, int(imp.get("strength", 5)))),
                "reason": str(imp.get("reason_ru", ""))[:200],
            }
        if per_sector:
            top_sec = max(per_sector, key=lambda k: per_sector[k]["strength"])
            top = per_sector[top_sec]
            return {"sectors": list(per_sector), "direction": top["direction"],
                    "strength": top["strength"], "days": days, "reason": top["reason"],
                    "per_sector": per_sector}

        # модель вернула старый формат (одно направление на все сектора)
        direction = obj.get("direction", "")
        if direction not in ("bullish", "bearish"):
            return None
        return {
            "sectors": sectors, "direction": direction,
            "strength": max(1, min(10, int(obj.get("strength", 5)))), "days": days,
            "reason": str(obj.get("reason_ru", ""))[:200],
        }
    except Exception as e:
        logger.debug(f"classify_geopolitical_impact error: {e}")
        return None

def get_sector_modifier_for_ticker(sector: str) -> dict | None:
    """Возвращает активный модификатор для сектора тикера, если есть."""
    modifiers = _load_sector_modifiers()
    return modifiers.get(sector)

def check_signal_against_sector_modifier(sector: str, tech_signal: str) -> dict:
    """
    Сравнивает технический сигнал с активным секторальным модификатором.

    Возвращает:
        conflict: True если сигнал идёт против направления модификатора
        warning_ru: понятное предупреждение на русском для вставки в
                    filter_status/текст анализа
    """
    mod = get_sector_modifier_for_ticker(sector)
    if not mod:
        return {"conflict": False, "warning_ru": ""}

    is_long  = "LONG" in tech_signal
    is_short = "SHORT" in tech_signal or "ВЫХОД" in tech_signal
    if not (is_long or is_short):
        return {"conflict": False, "warning_ru": ""}

    direction = mod["direction"]
    conflict = (
        (is_short and direction == "bullish") or
        (is_long and direction == "bearish")
    )

    if not conflict:
        return {"conflict": False, "warning_ru": ""}

    direction_ru = "бычий" if direction == "bullish" else "медвежий"
    days_left = round((mod["expires_at"] - time.time()) / 86400, 1)
    warning = (
        f"⚠️ Сектор под {direction_ru}им геополитическим фактором "
        f"(сила {mod['strength']}/10, ещё ~{days_left} дн.): {mod['reason']}. "
        f"Технический сигнал против этого фактора - повышенный риск."
    )
    return {"conflict": True, "warning_ru": warning}

# ============================================================================
# 🌍 НОВОСТНОЙ ДАЙДЖЕСТ МИРА И РОССИИ + ИИ-РАЗБОР СОБЫТИЙ + /whysector + /digest
# ============================================================================
# Зачем. Раньше «мировые новости» попадали в бота только через fetch_macro_news:
# ~28 точных фраз-ключей, MILITARY_GEO_STOPWORDS (вырезал Иран/Украину/дроны/НАТО
# и любой заголовок со словом «газа») и итоговый срез [:3]. ИИ классифицировал ОДИН
# заголовок и ставил ОДНО направление сразу на все найденные сектора, не видя ни
# движения рынка, ни других новостей. Здесь:
#   1) build_news_digest  - все ленты (РФ + мир + сырьё), без стоп-слов по войне/гео,
#      ранжирование по важности/кластеру/свежести, топ-N за окно;
#   2) ai_digest_events   - ИИ группирует заголовки в события и для КАЖДОГО сектора
#      даёт СВОЁ направление, обязан ссылаться на номера заголовков;
#   3) apply_digest_events_to_modifiers - секторальные модификаторы (со слиянием);
#   4) /whysector, /digest - ответ «почему сектор растёт» и «что бот видит».

WORLD_NEWS_RSS = [
    "https://feeds.bbci.co.uk/news/world/rss.xml",
    "https://www.theguardian.com/world/rss",
    "https://www.aljazeera.com/xml/rss/all.xml",
    "https://www.cnbc.com/id/100003114/device/rss/rss.html",
    "https://rss.nytimes.com/services/xml/rss/nyt/World.xml",
    "https://ria.ru/export/rss2/archive/index.xml",
    "https://lenta.ru/rss/news",
]
# свои ленты через запятую: WORLD_NEWS_RSS_EXTRA=https://a/rss,https://b/rss
WORLD_NEWS_RSS += [u.strip() for u in os.getenv("WORLD_NEWS_RSS_EXTRA", "").split(",")
                   if u.strip().startswith("http")]
RSS_SOURCE_TIER.update({
    "feeds.bbci.co.uk": 1, "www.theguardian.com": 1, "www.aljazeera.com": 1,
    "www.cnbc.com": 1, "rss.nytimes.com": 1, "ria.ru": 1, "lenta.ru": 2,
})

# --- Первоисточники: решения регуляторов приходят раньше пересказов в СМИ.
# Адреса ЦБ, ЕЦБ и EIA сверены с официальными страницами RSS; ФРС - по странице feeds
# (точное имя файла по памяти). Если лента недоступна (cbr.ru нередко закрыт для
# зарубежных IP) - она просто пропускается и видна в /digest в списке "не отвечают".
OFFICIAL_RSS = [
    "https://www.cbr.ru/rss/RssPress",                       # пресс-релизы ЦБ РФ: ставка, меры
    "https://www.cbr.ru/rss/eventrss",                       # выступления ЦБ РФ
    "https://www.ecb.europa.eu/rss/press.xml",               # ЕЦБ
    "https://www.eia.gov/rss/todayinenergy.xml",             # EIA: нефть/газ/запасы
    "https://www.eia.gov/rss/press_rss.xml",
    "https://www.federalreserve.gov/feeds/press_all.xml",    # ФРС
    "https://www.federalreserve.gov/feeds/press_monetary.xml",
]
# Telegram через ЛОКАЛЬНЫЙ RSSHub (RSSHUB_URL). Имена сверены с официальными страницами каналов.
# Только для дайджеста: в RUSSIAN_NEWS_RSS их нет, чтобы не замедлять новости по тикерам.
DIGEST_TG_OFFICIAL = [
    "centralbank_russia",     # Банк России (официальный канал)
    "minfin",                 # Минфин: бюджетное правило, ОФЗ, налоги
    "government_rus",         # Правительство
    "news_kremlin",           # Кремль. Новости
    "MID_Russia",             # МИД: санкции, заявления
    "minec_russia",           # Минэкономразвития
    "minenergo_official",     # Минэнерго
]
DIGEST_TG_NEWS = ["tass_agency", "rbc_news", "kommersant"]   # rian_ru не отдаёт ленту через RSSHub; ria.ru есть по сайту   # "молнии" быстрее сайтов
DIGEST_TG_EXTRA = [c.strip().lstrip("@") for c in os.getenv("DIGEST_EXTRA_TG_CHANNELS", "").split(",") if c.strip()]

# Google News RSS: единственный бесплатный способ получить заголовки Reuters/Bloomberg/FT.
# Отключается DIGEST_GOOGLE_NEWS=0. Издание берётся из суффикса заголовка " - Reuters".
DIGEST_GOOGLE_NEWS = os.getenv("DIGEST_GOOGLE_NEWS", "1") != "0"
_GN_QUERIES = [
    ("Russia sanctions OR \"Russian economy\" when:1d", "en"),
    ("OPEC OR \"oil prices\" OR Brent when:1d", "en"),
    ("\"Federal Reserve\" OR \"interest rates\" OR inflation when:1d", "en"),
    ("Ukraine OR Russia ceasefire OR \"peace talks\" OR refinery attack when:1d", "en"),
    ("ключевая ставка OR ЦБ OR рубль when:1d", "ru"),
    ("санкции OR нефть OR газ OR Минфин when:1d", "ru"),
]
def _google_news_urls() -> list[str]:
    from urllib.parse import quote_plus
    out = []
    for q, lang in _GN_QUERIES:
        hl, gl, ceid = ("ru", "RU", "RU:ru") if lang == "ru" else ("en-US", "US", "US:en")
        out.append(f"https://news.google.com/rss/search?q={quote_plus(q)}&hl={hl}&gl={gl}&ceid={ceid}")
    return out

def _digest_sources() -> list[str]:
    """Все ленты дайджеста (считается в момент вызова, чтобы подхватывать изменения списков)."""
    urls = list(RUSSIAN_NEWS_RSS) + list(COMMODITY_NEWS_RSS) + list(WORLD_NEWS_RSS) + OFFICIAL_RSS
    urls += [_tg(c) for c in DIGEST_TG_OFFICIAL + DIGEST_TG_NEWS + DIGEST_TG_EXTRA]
    if DIGEST_GOOGLE_NEWS:
        urls += _google_news_urls()
    return list(dict.fromkeys(urls))

RSS_SOURCE_TIER.update({
    "www.cbr.ru": 1, "www.ecb.europa.eu": 1, "www.eia.gov": 1, "www.federalreserve.gov": 1,
    "tg:centralbank_russia": 1, "tg:minfin": 1, "tg:government_rus": 1, "tg:news_kremlin": 1,
    "tg:MID_Russia": 1, "tg:minec_russia": 1, "tg:minenergo_official": 1,
    "tg:tass_agency": 1, "tg:rian_ru": 1, "tg:rbc_news": 2, "tg:kommersant": 2,
    "news.google.com": 2,
})
# Один и тот же издатель в RSS и в Telegram - НЕ два независимых источника (иначе кластер
# "ТАСС по сайту + ТАСС в Telegram" выглядел бы как подтверждение двумя изданиями).
_OUTLET_ALIASES = {
    "tg:tass_agency": "tass.ru", "tg:rian_ru": "ria.ru", "tg:rbc_news": "rssexport.rbc.ru",
    "tg:kommersant": "www.kommersant.ru", "tg:interfaxonline": "www.interfax.ru",
}
_GN_TIER1 = {"reuters", "bloomberg", "financial times", "ft", "associated press", "ap news", "the wall street journal",
             "wsj", "bbc news", "cnbc", "interfax", "tass", "tass.com", "kommersant", "rbc", "ведомости", "коммерсантъ", "интерфакс", "тасс"}

DIGEST_CACHE_TTL = 600       # сек, сбор лент
DIGEST_EVENTS_TTL = 1800     # сек, разбор ИИ того же набора заголовков
DIGEST_MIN_IMPORTANCE = 3

# (regex, важность 1-10, категория). Намеренно БЕЗ стоп-слов: война, санкции, Иран,
# удары по НПЗ и т.п. - как раз то, что двигает нефтегаз/транспорт/рубль.
_DIGEST_PATTERNS_RAW = [
    (r"ключев\w+ ставк|ставк\w+ цб|заседани\w+ (цб|банка россии)|набиуллин|key rate|bank of russia|банк россии", 9, "ЦБ РФ / ставка"),
    (r"\bфрс\b|\bfed\b|federal reserve|powell|пауэлл|fomc|ставк\w+ фрс", 8, "ФРС / мировые ЦБ"),
    (r"\becb\b|\bецб\b|\bboj\b|банк японии|\bpboc\b|народн\w+ банк китая|bank of england", 6, "ФРС / мировые ЦБ"),
    (r"санкци|sanction|эмбарго|embargo|\bswift\b|заморозк\w+ актив|price cap|потолок цен", 8, "Санкции"),
    (r"\bопек|\bopec|добыч\w+ нефти|oil output|oil production|баррел|brent|\burals\b|нефтян\w+ рынок", 8, "Нефть / ОПЕК"),
    (r"hormuz|ормуз|красн\w+ мор|red sea|танкер|tanker|\bнпз\b|refiner|нефтепровод|pipeline", 7, "Нефть / логистика"),
    (r"удар\w* по |атак\w+ (беспилот|дрон)|дрон\w* атак|drone (attack|strike)|missile|ракетн\w+ удар|обстрел|эскалац|escalat|"
     r"ceasefire|перемири|прекращени\w+ огня|peace (talks|deal|plan)|переговор|negotiat|мирн\w+ (план|соглашени)", 8, "Геополитика / война"),
    (r"тариф|tariff|торгов\w+ войн|trade war|пошлин", 7, "Торговля / тарифы"),
    (r"природн\w+ газ|\bлнг\b|\blng\b|газопровод|экспорт\w* газа|газов\w+ (рынок|экспорт)|\bгазпром|\bнорд стрим|nord stream", 6, "Газ"),
    (r"курс\w* (рубл|доллар|юан)|рубл\w+ (ослаб|укреп|упал|вырос)|usd/rub|юан[ьяеи]", 6, "Рубль / валюта"),
    (r"инфляци|\bcpi\b|\bввп\b|\bgdp\b|безработиц|recession|рецесси", 5, "Макро-данные"),
    (r"золот|gold price|драгметалл|palladium|палладий|никел|nickel|\bмед[ьи]\b|copper|алюмини", 5, "Металлы"),
    (r"бюджет|налог\w+|\bндпи\b|\bндс\b|минфин|минэкономразвития|госдум|windfall|\bофз\b|\bфнб\b|покупк\w+ валют|экспортн\w+ пошлин", 6, "Госрегулирование / налоги"),
    (r"дефолт|\bdefault\b|банкрот|bankrupt|делистинг|delist|приостанов\w+ торг|trading halt|отзыв лицензи", 7, "Дефолты / торги"),
    (r"допэмисси|байбек|buyback|дивиденд|dividend|отч[её]тност|net income|earnings|выручк|прибыл[ьи]|убыт[окы]", 4, "Корпоративное"),
    (r"китай|china|\bхуаве|huawei", 4, "Китай"),
]
_DIGEST_PATTERNS = [(re.compile(rx, re.I), sc, cat) for rx, sc, cat in _DIGEST_PATTERNS_RAW]

def _digest_importance(text: str) -> tuple[int, list[str]]:
    best, cats = 0, []
    for rx, sc, cat in _DIGEST_PATTERNS:
        if rx.search(text):
            if cat not in cats:
                cats.append(cat)
            best = max(best, sc)
    if len(cats) >= 2:  # новость сразу про несколько тем (санкции + нефть) важнее
        best = min(10, best + 1)
    return best, cats

def _title_tokens(t: str) -> set[str]:
    # первые 5 символов слова: "ставке"/"ставку", "ключевой"/"ключевую" дают один токен,
    # иначе один и тот же сюжет с разными падежами не склеивался в кластер
    return {w[:5] for w in re.findall(r"[a-zа-яё0-9]{4,}", t.lower())}

def _fmt_age(age_min: float) -> str:
    if age_min < 90:
        return f"{age_min:.0f} мин"
    if age_min < 2880:
        return f"{age_min / 60:.0f} ч"
    return f"{age_min / 1440:.0f} дн"

_digest_cache: dict = {}

async def build_news_digest(window_min: int = 1440, top_n: int = 24, force: bool = False,
                            sector: str | None = None) -> dict:
    """Собирает ВСЕ ленты (РФ + мир + сырьё), ранжирует и возвращает топ-N событий за окно.
    Элемент: id, title, desc, source, age_min, importance, cats, cluster, sources, link, sector_hit.

    sector - режим для /whysector: помимо топа по важности в дайджест попадают ВСЕ новости, где
    упомянут сектор или его компании (даже "неважные" по макро-словарю: отчёт Северстали, новость
    про НЛМК), иначе объяснять движение сектора было бы нечем."""
    key = (window_min, top_n, sector)
    now = time.time()
    c = _digest_cache.get(key)
    if c and not force and now - c["ts"] < DIGEST_CACHE_TTL:
        return c["val"]
    sector_kws = _sector_company_keywords(sector) if sector else []

    session = _get_http_session()
    headers = {"User-Agent": "Mozilla/5.0 (compatible; MOEXBot/1.0)"}
    sources = _digest_sources()
    sem = asyncio.Semaphore(10)  # локальный RSSHub ходит в Telegram - не заваливаем его десятками запросов разом

    async def _one(u: str):
        async with sem:
            return await _fetch_rss(session, u, headers, limit=60, timeout=15)

    results = await asyncio.gather(*[_one(u) for u in sources], return_exceptions=True)
    now_dt = datetime.now(timezone.utc)
    pool: list[dict] = []
    feeds_ok = 0
    scanned = 0
    failed: list[str] = []
    for url, res in zip(sources, results):
        if "/telegram/channel/" in url:
            domain = "tg:" + url.rsplit("/", 1)[-1].split("?")[0]
        else:
            domain = url.split("/")[2] if url.count("/") >= 2 else url
        if isinstance(res, Exception) or not res:
            failed.append(domain)
            continue
        feeds_ok += 1
        for it in res:
            title = (it.get("title") or "").strip()
            if not title:
                continue
            scanned += 1
            src = domain
            desc = (it.get("desc") or "")[:300]
            if domain == "news.google.com":
                # издание - в суффиксе заголовка " - Reuters"; описание Google News дублирует заголовок
                if " - " in title:
                    title, outlet = title.rsplit(" - ", 1)
                    outlet = outlet.strip()
                    src = "gn:" + outlet
                    if outlet.lower() in _GN_TIER1:
                        RSS_SOURCE_TIER.setdefault(src, 1)
                desc = ""
            low = title.lower()
            if any(sw in low for sw in OFFTOPIC_STOPWORDS):
                continue
            try:
                # "MSK" разбирается как "время без зоны" - трактуем как +03:00, а не UTC
                pub_dt = parsedate_to_datetime((it.get("pub", "") or "").replace(" MSK", " +0300"))
                if pub_dt.tzinfo is None:
                    pub_dt = pub_dt.replace(tzinfo=timezone.utc)
            except Exception:
                continue  # без даты не знаем свежесть - в дайджест не берём
            age = max(0.0, (now_dt - pub_dt).total_seconds() / 60)
            if age > window_min:
                continue
            imp, cats = _digest_importance(title + " " + desc)
            hit = False
            if sector:
                full_low = (title + " " + desc).lower()
                hit = (sector in tag_sectors_by_text(title + " " + desc)
                       or any(_search_word_in_text(k, full_low) for k in sector_kws))
            if imp < DIGEST_MIN_IMPORTANCE and not hit:
                continue
            pool.append({
                "title": title[:220], "desc": desc, "link": it.get("link", ""),
                "source": src, "tier": RSS_SOURCE_TIER.get(src, 2),
                "age_min": round(age, 0), "importance": imp, "cats": cats,
                "tokens": _title_tokens(title), "sector_hit": hit,
            })

    # кластеры: один и тот же сюжет в нескольких лентах = сильнее сигнал важности
    pool.sort(key=lambda x: (x["tier"], x["age_min"]))
    clusters: list[dict] = []
    for it in pool:
        placed = False
        for cl in clusters:
            inter = len(it["tokens"] & cl["tokens"])
            smaller = min(len(it["tokens"]), len(cl["tokens"])) or 1
            if inter >= 3 and inter / smaller >= 0.5:  # коэффициент перекрытия: длинный и короткий заголовок одного сюжета
                cl["members"].append(it)
                placed = True
                break
        if not placed:
            clusters.append({"tokens": it["tokens"], "members": [it]})

    ranked = []
    for cl in clusters:
        head = cl["members"][0]
        size = len({_OUTLET_ALIASES.get(m["source"], m["source"]) for m in cl["members"]})
        rank = (head["importance"] * 2 + (1 if head["tier"] == 1 else 0) + min(size - 1, 3)
                + (2 if head["age_min"] < 60 else 1 if head["age_min"] < 180 else 0))
        ranked.append((rank, head, size, [m["source"] for m in cl["members"]][:4],
                       any(m.get("sector_hit") for m in cl["members"])))
    ranked.sort(key=lambda x: -x[0])

    chosen = ranked[:top_n]
    if sector:   # новости сектора не должны вытесняться общим топом
        chosen += [r for r in ranked[top_n:] if r[4]][:15]
    items = []
    for i, (rank, head, size, srcs, hit) in enumerate(chosen, 1):
        it = {k: v for k, v in head.items() if k != "tokens"}
        it.update({"id": i, "cluster": size, "sources": srcs, "rank": rank, "sector_hit": hit})
        items.append(it)

    val = {"items": items, "ts": now, "feeds_ok": feeds_ok, "feeds_total": len(sources),
           "scanned": scanned, "pool": len(pool), "window_min": window_min, "failed": failed}
    _digest_cache[key] = {"ts": now, "val": val}
    return val

def _sector_company_keywords(sector: str) -> list[str]:
    """Названия и тикеры бумаг сектора для поиска новостей: теги сектора ("металл", "сталь")
    не знают про "Северсталь" или "НЛМК", а именно такие заголовки объясняют движение."""
    kws = set()
    for t, v in MOEX_STOCKS.items():
        if v[2] != sector:
            continue
        kws.add(t.lower())
        name = (v[1] or "").lower().strip()
        if name:
            kws.add(name)
            first = re.split(r"[\s\-]+", name)[0]
            if len(first) >= 4:
                kws.add(first)
    return sorted(k for k in kws if len(k) >= 2)

# --- сектора и контекст рынка ------------------------------------------------
def _allowed_sectors() -> list[str]:
    return sorted({v[2] for v in MOEX_STOCKS.values() if v[2]})

_imoex_chg_cache: dict = {"ts": 0.0, "val": None}

async def _imoex_day_change() -> float | None:
    """Изменение IMOEX за последнюю сессию в %, кэш 5 минут."""
    now = time.time()
    if now - _imoex_chg_cache["ts"] < 300:
        return _imoex_chg_cache["val"]
    val = None
    try:
        df = await fetch_imoex_index_candles(days=10, interval=24)
        if df is not None and len(df) >= 2:
            last, prev = float(df["close"].iloc[-1]), float(df["close"].iloc[-2])
            if prev:
                val = round((last / prev - 1) * 100, 2)
    except Exception as e:
        logger.debug(f"_imoex_day_change: {e}")
    _imoex_chg_cache.update(ts=now, val=val)
    return val

def _salvage_events(raw: str) -> list[dict]:
    """Достаёт события из "кривого" ответа ИИ: оборванного, с лишним текстом, с одним битым
    событием (например, неэкранированные кавычки). Ищем каждое начало {"ids": ... } и разбираем
    ЕГО отдельно - битое событие пропускается, остальные сохраняются."""
    out = []
    if not raw:
        return out
    dec = json.JSONDecoder()
    for m in re.finditer(r'\{\s*"ids"\s*:', raw):
        try:
            obj, _ = dec.raw_decode(raw, m.start())
        except Exception:
            continue
        if isinstance(obj, dict):
            out.append(obj)
    return out

def _ai_unavailable_reason(detail: str = "") -> str:
    """Почему нет ответа ИИ - чтобы /digest и /whysector не писали просто 'недоступен'."""
    if not get_ai_enabled():
        return "ИИ выключен (кнопка «ИИ: ВЫКЛ» или команда /ai) - включите его"
    if not _ai_provider_available():
        return "не задан ни один ключ ИИ (GEMINI_API_KEY, GROQ_API_KEY или OPENROUTER_API_KEY)"
    if detail == "unparsable":
        return "ИИ ответил, но ответ не удалось разобрать (обрезан или не JSON) - см. логи ai_digest_events"
    status = _ai_status_summary()
    if status:
        return f"провайдеры ИИ сейчас недоступны - {status}"
    return "провайдеры ИИ не вернули ответ (лимит, ошибка сети или модели) - причина в логах: Gemini / Groq / OpenRouter"

def _no_preview() -> dict:
    """Отключение превью ссылок независимо от версии python-telegram-bot: в >= 20.8 это
    link_preview_options, а старый disable_web_page_preview там объявлен устаревшим."""
    try:
        from telegram import LinkPreviewOptions
        return {"link_preview_options": LinkPreviewOptions(is_disabled=True)}
    except Exception:
        return {"disable_web_page_preview": True}

def _src_label(s: str) -> str:
    """Источник для людей: gn:Reuters -> Reuters, tg:banksta -> @banksta."""
    if s.startswith("gn:"):
        return s[3:]
    if s.startswith("tg:"):
        return "@" + s[3:]
    return s

def _extract_json(raw: str):
    m = re.search(r"\{.*\}", raw or "", re.DOTALL)
    if not m:
        return None
    body = m.group(0)
    for candidate in (body, re.sub(r",\s*([}\]])", r"\1", body)):   # вторая попытка: без висячих запятых
        try:
            return json.loads(candidate)
        except Exception:
            continue
    return None

# --- ИИ: события с направлением по каждому сектору --------------------------
_digest_events_cache: dict = {"key": "", "ts": 0.0, "events": [], "last_error": "", "provider": "", "last_raw": ""}

DIGEST_BG_AI_INTERVAL_MIN = int(os.getenv("DIGEST_BG_AI_INTERVAL_MIN", "180"))
_digest_bg_last_try = 0.0

async def ai_digest_events(digest: dict, force: bool = False, background: bool = False) -> list[dict]:
    """ИИ группирует заголовки в события и для КАЖДОГО сектора даёт своё направление.
    Анти-галлюцинации: событие обязано ссылаться на реальные номера заголовков, сектор -
    только из списка бота, всё остальное отбрасывается."""
    if not get_ai_enabled():
        _digest_events_cache["last_error"] = "off"
        return []
    if not _ai_provider_available():
        _digest_events_cache["last_error"] = "no_provider"
        return []
    items = digest.get("items") or []
    if not items:
        return []
    key = str(hash("|".join(it["title"][:60] for it in items)))
    now = time.time()
    c = _digest_events_cache
    if not force and c.get("key") == key and now - c.get("ts", 0) < DIGEST_EVENTS_TTL:
        return c["events"]
    if background and not force:
        # фон (гео-скан/брифинг): новые заголовки появляются постоянно, но звать ИИ каждые 30 минут нельзя -
        # бесплатные квоты (Gemini 20/сутки, OpenRouter 50/сутки) кончатся за час. Не чаще раза в N минут.
        global _digest_bg_last_try
        if now - _digest_bg_last_try < DIGEST_BG_AI_INTERVAL_MIN * 60:
            return c.get("events", [])
        _digest_bg_last_try = now

    sectors = _allowed_sectors()
    msk = datetime.now(timezone(timedelta(hours=3)))
    ctx = [f"Сейчас: {msk.strftime('%d.%m.%Y %H:%M')} МСК"]
    try:
        snap = await get_macro_snapshot()
        if snap.get("usd_rub") is not None:
            ctx.append(f"USD/RUB {snap['usd_rub']}")
        if snap.get("brent") is not None:
            ctx.append(f"Brent {snap['brent']}")
        if snap.get("gold") is not None:
            ctx.append(f"Золото {snap['gold']}")
    except Exception:
        pass
    imoex = await _imoex_day_change()
    if imoex is not None:
        ctx.append(f"IMOEX за последнюю сессию {imoex:+.2f}%")

    lines = []
    for it in items:
        extra = f" ({it['cluster']} источн.)" if it.get("cluster", 1) > 1 else ""
        lines.append(f"[{it['id']}] ({it['source']}, {_fmt_age(it['age_min'])} назад{extra}) {news_display_text(it, 230)}")

    prompt = f"""Ты - аналитик российского фондового рынка (MOEX). Ниже заголовки главных новостей мира и России.

КОНТЕКСТ: {'; '.join(ctx)}

ЗАГОЛОВКИ:
{chr(10).join(lines)}

Задание: выдели до 8 САМЫХ важных для рынка РФ событий (объединяй заголовки об одном сюжете).
Для каждого события оцени влияние на сектора из списка: {', '.join(sectors)}.

ПРАВИЛА:
1. Используй ТОЛЬКО эти заголовки. Не добавляй факты, цифры, даты, которых в них нет.
2. Для КАЖДОГО сектора направление СВОЁ: одно событие бывает бычьим для одного сектора и медвежьим
   для другого (рост ключевой ставки - плюс банкам, минус девелоперам; рост нефти - плюс нефтегазу, минус транспорту).
3. Сектор только из списка. Если влияние на рынок РФ неочевидно - impacts: [] (не выдумывай).
4. ids - номера заголовков события. Событие без ids недопустимо.
5. horizon: immediate (уже влияет), intraday (в течение дня), swing (дни), background (общий фон).
6. confidence 0-100: если сомневаешься, ставь ниже 60.

Ответь ОДНИМ JSON-объектом без пояснений и без markdown. Пример структуры (значения подставь свои):
{{"events":[{{"ids":[1,4],"headline_ru":"ЦБ поднял ключевую ставку до 18%","region":"РФ","category":"ЦБ","importance":9,"horizon":"intraday","confidence":85,"impacts":[{{"sector":"банки","direction":"bullish","strength":7,"reason_ru":"растёт процентная маржа"}}]}}]}}
Допустимые значения: region - "РФ" или "МИР"; importance и strength - целые 1-10; confidence - целое 0-100;
horizon - immediate, intraday, swing или background; direction - bullish или bearish.
Внутри текстовых полей не используй двойные кавычки."""

    events: list[dict] = []
    try:
        loop = asyncio.get_event_loop()
        await _ai_rate_limiter.acquire()
        # до 8 событий с секторами - это 1500-2000 токенов, лимита по умолчанию (400) мало
        raw = await loop.run_in_executor(None, lambda: _gemini_call(prompt, max_tokens=2500, json_mode=True))
        _digest_events_cache["provider"] = _last_ai_provider
        _digest_events_cache["last_raw"] = (raw or "")[:240]
        obj = _extract_json(raw)
        raw_events = (obj or {}).get("events") if isinstance(obj, dict) else None
        raw_events = raw_events or _salvage_events(raw)
        if not raw:
            _digest_events_cache["last_error"] = "empty"
        elif not raw_events:
            _digest_events_cache["last_error"] = "unparsable"
            logger.warning(f"ai_digest_events: ответ ИИ не разобран ({_last_ai_provider}, {len(raw)} симв.): {raw[:240]!r}")
        valid_ids = {it["id"]: it for it in items}
        for ev in raw_events or []:
            try:
                ids = [int(i) for i in ev.get("ids", []) if int(i) in valid_ids]
                if not ids:
                    continue  # выдумал номера - отбрасываем
                horizon = str(ev.get("horizon", "intraday")).lower()
                if horizon not in ("immediate", "intraday", "swing", "background"):
                    horizon = "intraday"
                impacts = []
                for imp in ev.get("impacts", []) or []:
                    sec = str(imp.get("sector", "")).strip()
                    d = str(imp.get("direction", "")).strip().lower()
                    if sec not in sectors or d not in ("bullish", "bearish"):
                        continue
                    impacts.append({
                        "sector": sec, "direction": d,
                        "strength": max(1, min(10, int(imp.get("strength", 5)))),
                        "reason_ru": str(imp.get("reason_ru", ""))[:140],
                    })
                events.append({
                    "ids": ids,
                    "headline_ru": str(ev.get("headline_ru", ""))[:160] or valid_ids[ids[0]]["title"][:160],
                    "region": "МИР" if "МИР" in str(ev.get("region", "")).upper() else "РФ",
                    "category": str(ev.get("category", ""))[:40],
                    "importance": max(1, min(10, int(ev.get("importance", 5)))),
                    "horizon": horizon,
                    "confidence": max(0, min(100, int(ev.get("confidence", 50)))),
                    "impacts": impacts,
                    "sources": sorted({valid_ids[i]["source"] for i in ids}),
                    "age_min": min(valid_ids[i]["age_min"] for i in ids),
                })
            except (TypeError, ValueError):
                continue
    except Exception as e:
        logger.warning(f"ai_digest_events: {e}")
        return c.get("events", []) if c.get("key") == key else []

    events.sort(key=lambda e: (-e["importance"], e["age_min"]))
    _digest_events_cache.update(key=key, ts=now, events=events)
    if events:
        _digest_events_cache["last_error"] = ""
    return events

def get_cached_digest_events(sector: str | None = None, limit: int = 3) -> list[dict]:
    """Только из памяти (без сети) - безопасно вызывать из анализа сигнала."""
    c = _digest_events_cache
    if time.time() - c.get("ts", 0) > 3 * 3600:
        return []
    out = [e for e in c.get("events", [])
           if e["confidence"] >= 60 and (sector is None or any(i["sector"] == sector for i in e["impacts"]))]
    return out[:limit]

def apply_digest_events_to_modifiers(events: list[dict]) -> int:
    """События с уверенностью >=65 и значимым горизонтом -> секторальные модификаторы."""
    n = 0
    for ev in events:
        if ev["confidence"] < 65 or ev["horizon"] == "background":
            continue
        days = 1.0 if ev["horizon"] in ("immediate", "intraday") else 3.0
        for imp in ev["impacts"]:
            if imp["strength"] < 4:
                continue
            _set_sector_modifier(imp["sector"], imp["direction"], imp["strength"],
                                 f"{ev['headline_ru']}: {imp['reason_ru']}"[:200], days)
            n += 1
    return n

def _apply_classification(c: dict) -> None:
    """Пишет модификаторы по результату classify_geopolitical_impact: у каждого
    сектора своё направление (раньше одно на все найденные сектора)."""
    per = c.get("per_sector")
    if per:
        for sec, d in per.items():
            if d["direction"] == "neutral":
                continue
            _set_sector_modifier(sec, d["direction"], d["strength"], d["reason"], c["days"])
    else:
        for sec in c["sectors"]:
            _set_sector_modifier(sec, c["direction"], c["strength"], c["reason"], c["days"])

# --- движение секторов -------------------------------------------------------
_sector_moves_cache: dict = {}
_sector_move_last: dict[str, tuple[float, float]] = {}   # сектор -> (ts, avg_pct), для промпта сигналов

async def _ticker_day_change(figi: str):
    """(изменение за последнюю БУДНЮЮ сессию в %, дата сессии) или None.
    Свечи субботы/воскресенья не берём: выходные торги идут лишь по части тикеров, и сравнивать
    "субботу" одной бумаги с "пятницей" другой нельзя - средние по сектору получались бы кривыми."""
    try:
        df = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_DAY", 8)
        if df is None or len(df) < 2:
            return None
        asof = None
        if "timestamp" in df.columns:
            msk = pd.to_datetime(df["timestamp"], utc=True).dt.tz_convert("Europe/Moscow")
            keep = (msk.dt.weekday < 5).values
            df, msk = df[keep], msk[keep]
            if len(df) < 2:
                return None
            asof = msk.iloc[-1].date()
        last, prev = float(df["close"].iloc[-1]), float(df["close"].iloc[-2])
        return ((last / prev - 1) * 100, asof) if prev else None
    except Exception:
        return None

async def compute_sector_moves(sectors: list[str] | None = None, per_sector_cap: int = 5) -> dict:
    """Дневное изменение секторов по тикерам MOEX_STOCKS. Для явного списка секторов
    берём все тикеры, для обзора всех секторов - не больше per_sector_cap на сектор."""
    ck = tuple(sorted(sectors)) if sectors else ("*",)
    now = time.time()
    c = _sector_moves_cache.get(ck)
    if c and now - c["ts"] < 300:
        return c["val"]
    target = sectors or _allowed_sectors()
    sem = asyncio.Semaphore(6)

    async def one(t: str, figi: str):
        async with sem:
            return t, await _ticker_day_change(figi)

    jobs, owner = [], {}
    for s in target:
        tks = [(t, v[0]) for t, v in MOEX_STOCKS.items() if v[2] == s and v[0]]
        if not sectors:
            tks = tks[:per_sector_cap]
        for t, figi in tks:
            jobs.append(one(t, figi))
            owner[t] = s
    res = await asyncio.gather(*jobs, return_exceptions=True)
    by_sector: dict[str, list[tuple]] = {}
    for r in res:
        if isinstance(r, Exception) or r[1] is None:
            continue
        pct, asof = r[1]
        by_sector.setdefault(owner[r[0]], []).append((r[0], pct, asof))
    out = {}
    for s, lst in by_sector.items():
        pcts = [p for _, p, _ in lst]
        dates = [d for _, _, d in lst if d]
        out[s] = {"avg_pct": round(sum(pcts) / len(pcts), 2), "n": len(lst),
                  "up": sum(1 for p in pcts if p > 0), "down": sum(1 for p in pcts if p < 0),
                  "asof": max(set(dates), key=dates.count) if dates else None,
                  "mixed_dates": len(set(dates)) > 1,
                  "movers": sorted(((t, round(p, 2)) for t, p, _ in lst), key=lambda x: -abs(x[1]))}
        _sector_move_last[s] = (now, out[s]["avg_pct"])
    _sector_moves_cache[ck] = {"ts": now, "val": out}
    return out

def _sector_signals_today(sector: str, hours: int = 24) -> list[str]:
    tickers = {t for t, v in MOEX_STOCKS.items() if v[2] == sector}
    cutoff = datetime.now(timezone.utc) - timedelta(hours=hours)
    latest: dict[str, dict] = {}
    try:
        entries = _lrange_log(RK_SIGNAL_LOG, 1000)
    except Exception:
        entries = []
    for e in entries:
        tk = e.get("ticker")
        if tk not in tickers:
            continue
        sig = e.get("tech_signal", "")
        if not ("LONG" in sig or "SHORT" in sig or "ВЫХОД" in sig):
            continue
        try:
            ts = datetime.fromisoformat(e["ts"])
            if ts.tzinfo is None:
                ts = ts.replace(tzinfo=timezone.utc)
        except Exception:
            continue
        if ts < cutoff:
            continue
        if tk not in latest or ts > latest[tk]["_ts"]:
            latest[tk] = {**e, "_ts": ts}
    out = []
    for tk, e in sorted(latest.items(), key=lambda x: x[1]["_ts"]):
        hhmm = e["_ts"].astimezone(timezone(timedelta(hours=3))).strftime("%H:%M")
        out.append(f"{tk} {e.get('final_signal') or e.get('tech_signal')} ({hhmm} МСК)")
    return out

_SECTOR_ALIASES = {
    "банк": "банки", "банковский": "банки", "сбер": "банки",
    "нефть": "нефтегаз", "газ": "нефтегаз", "нефтяники": "нефтегаз", "нефтегаз": "нефтегаз",
    "айти": "IT", "ай-ти": "IT", "it": "IT", "технологии": "IT",
    "застройщики": "девелопмент", "девелоперы": "девелопмент", "недвижимость": "девелопмент",
    "электроэнергетика": "энергетика", "энергетики": "энергетика",
    "удобрения": "химия", "агро": "АПК", "сельхоз": "АПК", "лес": "лесопромышленность",
    "маркетплейсы": "e-commerce", "ecommerce": "e-commerce", "золотодобытчики": "золото",
    "металл": "металлы", "сталь": "металлы", "связь": "телеком", "кибер": "кибербезопасность",
}

def _match_sector(arg: str) -> str | None:
    a = arg.strip().lower()
    if not a:
        return None
    low = {s.lower(): s for s in _allowed_sectors()}
    if a in low:
        return low[a]
    if a in _SECTOR_ALIASES:
        return _SECTOR_ALIASES[a]
    if len(a) >= 3:
        for k, s in low.items():
            if k.startswith(a):
                return s
        for k, s in _SECTOR_ALIASES.items():
            if k.startswith(a):
                return s
    return None

def _clean_ai_text(t: str, limit: int = 1100) -> str:
    t = re.sub(r"[*_`#>]+", "", t or "").strip()
    t = re.sub(r"\n{3,}", "\n\n", t)
    return t[:limit]

async def explain_sector_move(sector: str) -> str:
    """HTML-ответ на «почему сектор растёт/падает»: факты о движении + пронумерованные
    источники + ИИ, которому запрещено придумывать причины вне этих данных."""
    moves_all, imoex = await asyncio.gather(compute_sector_moves([sector]), _imoex_day_change(),
                                            return_exceptions=True)
    mv = moves_all.get(sector) if isinstance(moves_all, dict) else None
    imoex = imoex if isinstance(imoex, (int, float)) else None

    if not mv:
        return (f"⚠️ Не удалось получить котировки сектора <b>{esc(sector)}</b> "
                f"(нет данных по свечам). Попробуйте позже.")

    avg = mv["avg_pct"]
    asof = mv.get("asof")
    msk = timezone(timedelta(hours=3))
    now_msk = datetime.now(msk)
    today_msk = now_msk.date()
    closed = bool(asof and asof != today_msk)   # биржа сегодня не торгует: данные прошлой сессии

    # Окно новостей: обычно сутки, но если биржа закрыта (выходные/праздник), движение случилось
    # в день сессии - окно в 24 ч его бы уже не захватило (в воскресенье утром пятница = 40+ часов).
    window_min, hours_since_close = 1440, 0.0
    if closed:
        session_start = datetime.combine(asof, datetime.min.time().replace(hour=9), tzinfo=msk)
        session_end = datetime.combine(asof, datetime.min.time().replace(hour=19), tzinfo=msk)
        window_min = int(min(4320, max(1440, (now_msk - session_start).total_seconds() / 60 + 60)))
        hours_since_close = max(0.0, (now_msk - session_end).total_seconds() / 3600)
    try:
        digest = await build_news_digest(window_min=window_min, top_n=40, sector=sector)
    except Exception as e:
        logger.warning(f"explain_sector_move digest: {e}")
        digest = {}
    items = digest.get("items", []) if isinstance(digest, dict) else []
    if closed:
        word = "вырос" if avg > 0.3 else "упал" if avg < -0.3 else "почти не изменился"
    else:
        word = "растёт" if avg > 0.3 else "падает" if avg < -0.3 else "почти не меняется"
    arrow = "📈" if avg > 0.3 else "📉" if avg < -0.3 else "➖"

    # источники: новости сектора + главное в мире + факты по двум главным движущимся бумагам
    sector_items = [it for it in items if it.get("sector_hit")]
    top_world = [it for it in items if not it.get("sector_hit")][:6]
    sources: list[dict] = []
    for it in sector_items[:10]:
        sources.append({"kind": "sector", "label": _src_label(it["source"]), "age_min": it["age_min"], "text": news_display_text(it, 230)})
    for it in top_world:
        sources.append({"kind": "world", "label": _src_label(it["source"]), "age_min": it["age_min"], "text": news_display_text(it, 230)})
    movers = mv["movers"][:2]
    try:
        company = await asyncio.wait_for(
            asyncio.gather(*[fetch_russian_news(t, sector) for t, _ in movers], return_exceptions=True), timeout=40)
    except Exception:
        company = []
    for (t, _), res in zip(movers, company):
        if isinstance(res, Exception):
            continue
        for it in [x for x in res if x.get("is_specific")][:2]:
            sources.append({"kind": "company", "label": f"компания {t}", "age_min": it.get("age_min", 0),
                            "text": news_display_text(it, 230)})
    sources = sources[:16]

    events = get_cached_digest_events(sector, limit=5)   # из фонового скана, нового вызова ИИ не делаем
    ev_lines = []
    for e in events:
        imp = next((i for i in e["impacts"] if i["sector"] == sector), None)
        if imp and e["confidence"] >= 60:
            ev_lines.append(f"- {e['headline_ru']} -> {'бычье' if imp['direction'] == 'bullish' else 'медвежье'} "
                            f"{imp['strength']}/10: {imp['reason_ru']}")
    mod = get_sector_modifier_for_ticker(sector)
    signals = _sector_signals_today(sector)

    movers_txt = ", ".join(f"{t} {p:+.1f}%" for t, p in mv["movers"][:6])
    facts = [f"Сектор «{sector}»: в среднем {avg:+.2f}% за последнюю сессию ({mv['n']} бумаг: "
             f"{mv['up']} растут, {mv['down']} падают).", f"Бумаги: {movers_txt}."]
    if imoex is not None:
        facts.append(f"IMOEX за ту же сессию: {imoex:+.2f}% (сектор относительно индекса: {avg - imoex:+.2f} п.п.).")
    if closed:
        facts.append(f"Биржа сегодня закрыта; разбирается сессия {asof:%d.%m}, новости собраны за {window_min // 60} ч. "
                     f"С окончания сессии прошло около {hours_since_close:.0f} ч: новости МОЛОЖЕ этого срока вышли "
                     f"ПОСЛЕ сессии и не могли вызвать её движение (они важны для следующих торгов).")
    try:
        snap = await get_macro_snapshot()
        mp = []
        if snap.get("usd_rub") is not None: mp.append(f"USD/RUB {snap['usd_rub']}")
        if snap.get("brent") is not None: mp.append(f"Brent {snap['brent']}")
        if snap.get("gold") is not None: mp.append(f"золото {snap['gold']}")
        if mp:
            facts.append("Макро: " + ", ".join(mp) + ".")
    except Exception:
        pass
    if mod and mod.get("direction") in ("bullish", "bearish"):
        facts.append(f"Активный фактор сектора в боте: {'бычий' if mod['direction'] == 'bullish' else 'медвежий'} "
                     f"{mod['strength']}/10 - {mod.get('reason', '')}")
    if ev_lines:
        facts.append("Выводы по событиям дайджеста:\n" + "\n".join(ev_lines))
    facts.append("Сигналы бота за сутки по сектору: " + ("; ".join(signals) if signals else "не выдавал."))

    src_lines = [f"[{i}] ({'общий фон, ' if s['kind'] == 'world' else ''}{s['label']}, {_fmt_age(s['age_min'])} назад) {s['text']}"
                 for i, s in enumerate(sources, 1)]

    ai_text = ""
    if get_ai_enabled() and (gemini_model or groq_client or openrouter_client):
        prompt = f"""Ты - аналитик рынка MOEX. Объясни трейдеру, ПОЧЕМУ сектор «{sector}» {word} в последнюю сессию.

ДАННЫЕ О ДВИЖЕНИИ (достоверные, из котировок):
{chr(10).join(facts)}

ИСТОЧНИКИ (пронумерованы; другой информации у тебя нет):
{chr(10).join(src_lines) if src_lines else '(релевантных новостей не найдено)'}

ПРАВИЛА:
1. Причины бери ТОЛЬКО из данных и источников выше, ссылайся номером [N].
2. Не выдумывай новости, цифры, даты. Если источники не объясняют движение - прямо так и скажи.
3. Отдели «подтверждено новостями» (есть [N]) от «гипотезы» (логично, но источника нет).
4. Сравни с IMOEX: если сектор движется вместе с индексом - это общерыночное движение, а не секторальное.
5. Новость про другое или вышедшая после окончания сессии - не причина движения. Источники с пометкой «общий фон» - не про этот сектор:
   используй их, только если связь с сектором очевидна (ставка ЦБ -> банки, нефть -> нефтегаз), иначе игнорируй.
Формат (без markdown и звёздочек, до 900 символов):
Причина: ...
Что ещё влияет: ...
Гипотеза (без подтверждения): ... (если нет - пропусти строку)
Для сигналов: одно предложение - есть ли смысл искать лонги/шорты в секторе и чего остерегаться (движение уже в цене?)."""
        try:
            loop = asyncio.get_event_loop()
            await _ai_rate_limiter.acquire()
            ai_text = _clean_ai_text(await loop.run_in_executor(None, lambda: _gemini_call(prompt, max_tokens=900)))
            if ai_text and ai_text[-1] not in ".!?…)»\"'" and "оборван" in (_last_ai_provider or ""):
                ai_text += " …(ответ ИИ оборван, повторите запрос)"
        except Exception as e:
            logger.warning(f"explain_sector_move AI: {e}")

    head = (f"{arrow} <b>Сектор {esc(sector)} {word}: {avg:+.2f}%</b>"
            + (f" (IMOEX {imoex:+.2f}%)" if imoex is not None else ""))
    parts = [head]
    if closed:
        parts.append(f"<i>Биржа сегодня не торгует - данные сессии {asof:%d.%m}</i>")
    if mv.get("mixed_dates"):
        parts.append("<i>⚠️ у части бумаг дата последней свечи разная - сравнение условное</i>")
    parts += [f"<i>{esc(movers_txt)}</i>", ""]
    if ai_text:
        parts.append(esc(ai_text))
    else:
        parts.append(f"🤖 ИИ недоступен: {esc(_ai_unavailable_reason())}. Ниже только данные, без объяснения.")
    if signals:
        parts += ["", "🔔 <b>Сигналы бота за сутки:</b> " + esc("; ".join(signals))]
    if sources:
        # показываем именно те номера, на которые сослался ИИ (иначе [12] нельзя проверить)
        cited = sorted({int(n) for n in re.findall(r"\[(\d+)\]", ai_text) if 1 <= int(n) <= len(sources)}) if ai_text else []

        def _line(i: int) -> str:
            sx = sources[i - 1]
            return f"[{i}] {esc(sx['text'][:90])} <i>({esc(sx['label'])}, {_fmt_age(sx['age_min'])})</i>"

        if cited:
            parts += ["", "📰 <b>Источники:</b>"] + [_line(i) for i in cited[:10]]
        else:
            sec_idx = [i for i, sx in enumerate(sources, 1) if sx["kind"] != "world"]
            world_idx = [i for i, sx in enumerate(sources, 1) if sx["kind"] == "world"]
            if sec_idx:
                parts += ["", "📰 <b>Новости сектора:</b>"] + [_line(i) for i in sec_idx[:5]]
            else:
                parts += ["", "📰 <i>Новостей по сектору за сутки не найдено.</i>"]
            if world_idx:
                parts += ["", "🌐 <b>Общий фон (может не относиться к сектору):</b>"] + [_line(i) for i in world_idx[:3]]
    parts += ["", "<i>Заголовки показывают совпадение по времени, а не доказанную причину.</i>"]
    return "\n".join(parts)[:3900]

def _sector_pick_score(m: dict) -> float:
    """Сектор "дня" для /whysector без аргумента: сила движения, умноженная на широту
    (доля бумаг в одну сторону) и штраф за малую выборку. Раньше брался просто максимум |среднего|:
    два тикера (-3.0% и +0.1%) давали "сектор падает -1.46%" из-за одного выброса."""
    n = m.get("n", 0)
    if not n:
        return 0.0
    return abs(m["avg_pct"]) * (max(m["up"], m["down"]) / n) * min(1.0, n / 3)

async def cmd_whysector(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/whysector банки - почему сектор растёт/падает. Без аргумента - сильнейший сектор дня."""
    msg = update.message
    arg = " ".join(context.args).strip() if context.args else ""
    sector = None
    if arg:
        sector = _match_sector(arg)
        if not sector:
            await msg.reply_text("❓ Не понял сектор «" + arg + "». Доступны: " + ", ".join(_allowed_sectors()))
            return
    status = await msg.reply_text("🔎 Собираю котировки и новости...")
    try:
        if not sector:
            # обзор всех секторов: <=3 бумаги на сектор (~44 запроса, около 30 с через общий
            # ограничитель Tinkoff, который делит очередь со сканером) и запас по времени
            await status.edit_text("🔎 Сравниваю все сектора, это займёт до минуты...")
            allm = await asyncio.wait_for(compute_sector_moves(per_sector_cap=3), timeout=150)
            if not allm:
                await status.edit_text("⚠️ Нет данных по секторам (проверьте доступ к свечам).")
                return
            # сектора из 1-2 бумаг не выбираем автоматически (один выброс = "движение сектора"); по явному
            # запросу /whysector золото они доступны. Если крупных секторов нет - берём все.
            cands = {k: v for k, v in allm.items() if v["n"] >= 3} or allm
            sector = max(cands, key=lambda k: _sector_pick_score(cands[k]))
        text = await asyncio.wait_for(explain_sector_move(sector), timeout=150)
        await status.edit_text(text, parse_mode="HTML", **_no_preview())
    except asyncio.TimeoutError:
        await status.edit_text("⏱ Слишком долго собираются данные, попробуйте ещё раз.")
    except Exception as e:
        logger.warning(f"cmd_whysector: {e}")
        await status.edit_text(f"⚠️ Ошибка: {esc(str(e))[:200]}")

async def cmd_digest(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/digest - что бот сейчас видит в новостях мира и РФ и как ИИ их разобрал."""
    status = await update.message.reply_text("🌍 Собираю ленты...")
    try:
        dg = await asyncio.wait_for(build_news_digest(top_n=20), timeout=120)
        events = await ai_digest_events(dg)
        try:   # то же, что делает фоновый скан: события -> секторные факторы (/sectors заполнится сразу)
            applied = apply_digest_events_to_modifiers(events) if events else 0
        except Exception as _e:
            logger.warning(f"cmd_digest apply modifiers: {_e}")
            applied = 0
        lines = [f"🌍 <b>Дайджест мира и РФ</b> (ленты {dg['feeds_ok']}/{dg['feeds_total']}, "
                 f"просмотрено {dg['scanned']}, важных {dg['pool']}, за {dg['window_min'] // 60} ч)", ""]
        if events:
            for e in events[:8]:
                imps = ", ".join(f"{'📈' if i['direction'] == 'bullish' else '📉'}{i['sector']} {i['strength']}"
                                 for i in e["impacts"]) or "влияние неочевидно"
                lines.append(f"• [{e['region']}] <b>{esc(e['headline_ru'])}</b>\n   {esc(imps)} "
                             f"<i>({e['confidence']}%, {e['horizon']})</i>")
        else:
            reason = _ai_unavailable_reason(_digest_events_cache.get("last_error", ""))
            lines.append(f"<i>🤖 ИИ-разбор недоступен: {esc(reason)}.</i>")
            if _digest_events_cache.get("last_error") == "unparsable":
                lines.append(f"<i>Ответил: {esc(_digest_events_cache.get('provider') or '?')}. Начало ответа:</i>\n"
                             f"<code>{esc(_digest_events_cache.get('last_raw', '')[:200])}</code>")
            lines.append("<i>Сырые заголовки по важности:</i>")
            for it in dg["items"][:10]:
                lines.append(f"• [{esc(', '.join(it['cats'][:1]))}] {esc(it['title'][:110])} "
                             f"<i>({esc(_src_label(it['source']))}, {_fmt_age(it['age_min'])})</i>")
        if events and applied:
            lines += ["", f"✅ Обновлено секторных факторов: {applied} (смотрите /sectors)"]
        if dg.get("failed"):
            shown = ", ".join(_src_label(f) for f in dg["failed"][:10]) + (f" и ещё {len(dg['failed']) - 10}" if len(dg["failed"]) > 10 else "")
            lines += ["", f"⚠️ <b>Не отвечают или пусты ({len(dg['failed'])}):</b> {esc(shown)}"]
        if dg["feeds_ok"] < dg["feeds_total"] // 2:
            lines += ["⚠️ Больше половины лент не отвечают - картина неполная."]
        await status.edit_text("\n".join(lines)[:3900], parse_mode="HTML", **_no_preview())
    except Exception as e:
        logger.warning(f"cmd_digest: {e}")
        await status.edit_text(f"⚠️ Ошибка: {esc(str(e))[:200]}")


# ============================================================================
# 📊 НАСТРОЕНИЕ РЫНКА РФ: кто преобладает - быки или медведи (/sentiment, /longshort)
# ============================================================================
# Откуда берутся данные и что из этого надёжно:
#  * Ширина рынка (считает сам бот по дневным свечам Tinkoff): доля растущих акций, доля выше своей
#    20-дневной средней, новые 20-дневные максимумы/минимумы - это и есть "кто сегодня сильнее".
#  * Тренд индекса IMOEX относительно средних 20/50 дней (свечи MOEX ISS).
#  * Срочный рынок: открытые позиции физических (FIZ) и юридических (YUR) лиц по фьючерсам - единственные
#    ОФИЦИАЛЬНЫЕ данные о лонгах и шортах в РФ. Внутридневные (5 минут, раздел futoi в ISS/apim) - по платной
#    подписке AlgoPack: задайте MOEX_ALGOPACK_TOKEN. Без токена пробуем бесплатную дневную таблицу
#    (/iss/statistics/engines/futures/markets/forts/openpositions). Формат ответа читается "по смыслу"
#    (ищем колонки группы клиентов и длинных/коротких позиций), а если разобрать не вышло - команда
#    показывает, что именно пришло. По акциям (кроме фьючерсов на них) биржа данных о шортах не публикует.
#  Фьючерсы - игра с нулевой суммой: позиции физиков зеркальны позициям юриков. Поэтому смотрим не на
#  "сумму лонгов и шортов рынка", а на то, КАК РАСПРЕДЕЛЕНЫ участники (доля лонга у розницы и у крупных игроков).
MOEX_ALGOPACK_TOKEN = os.getenv("MOEX_ALGOPACK_TOKEN", "").strip()

# (код контракта в futoi, название, возможные коды базового актива в бесплатной статистике ISS)
SENTIMENT_FORTS = [
    ("MX", "Индекс МосБиржи", ["MIX", "MXI", "MX", "IMOEXF"]),
    ("RI", "Индекс РТС", ["RTS", "RI"]),
    ("SR", "Сбербанк", ["SBRF", "SR"]),
    ("GZ", "Газпром", ["GAZR", "GZ"]),
    ("LK", "Лукойл", ["LKOH", "LK"]),
    ("Si", "USD/RUB", ["Si", "USDRUBF"]),
    ("BR", "Brent", ["BR"]),
]
SENTIMENT_STOCK_CODES = {"MX", "RI", "SR", "GZ", "LK"}   # из них считаем "фондовый" итог по срочному рынку
SENTIMENT_TTL = 600

_G_KEYS = ("clgroup", "client_group", "clientgroup", "group")
_L_KEYS = ("pos_long", "open_position_long", "open_positions_long", "long", "longpos", "long_pos")
_S_KEYS = ("pos_short", "open_position_short", "open_positions_short", "short", "shortpos", "short_pos")
_D_KEYS = ("tradedate", "trade_date", "date", "trade_session_date")
_T_KEYS = ("tradetime", "moment", "time")

def _iss_tables(data) -> dict[str, list[dict]]:
    """Любой ответ ISS JSON -> {имя блока: [записи с ключами в нижнем регистре]}."""
    out: dict[str, list[dict]] = {}
    if not isinstance(data, dict):
        return out
    for name, blk in data.items():
        if isinstance(blk, dict) and isinstance(blk.get("columns"), list) and isinstance(blk.get("data"), list):
            cols = [str(c).lower() for c in blk["columns"]]
            out[name] = [dict(zip(cols, row)) for row in blk["data"] if isinstance(row, (list, tuple))]
    return out

def _first_key(rec: dict, keys: tuple):
    for k in keys:
        if k in rec and rec[k] is not None:
            return rec[k]
    return None

def _num_or_none(v):
    try:
        return float(v)
    except (TypeError, ValueError):
        return None

def _fuzzy_pos(r: dict, side: str):
    """Если точных названий колонок нет - ищем колонку вида *open*/*pos* + long/short
    (без числа участников, изменений и долей)."""
    for k, v in r.items():
        lk = str(k).lower()
        if side in lk and ("pos" in lk or "open" in lk) and not any(
                x in lk for x in ("num", "person", "chang", "diff", "share", "pct", "percent", "delta")):
            n = _num_or_none(v)
            if n is not None:
                return n
    return None

def parse_forts_positions(data) -> tuple[list[dict], list[str]]:
    """(строки позиций FIZ/YUR, описание колонок найденных таблиц для диагностики)."""
    rows, seen = [], []
    for name, recs in _iss_tables(data).items():
        if recs:
            seen.append(f"{name}: {', '.join(list(recs[0])[:14])}")
        for r in recs:
            g = str(_first_key(r, _G_KEYS) or "").strip().lower()
            if g not in ("fiz", "yur"):
                # дневная таблица ISS (statistics/.../openpositions): группа задана флагом is_fiz (1 - физлица, 0 - юрлица)
                _isf = r.get("is_fiz")
                if _isf is not None and str(_isf).strip() != "":
                    g = "fiz" if str(_isf).strip().lower() in ("1", "true", "t", "y", "да") else "yur"
            lo, sh = _num_or_none(_first_key(r, _L_KEYS)), _num_or_none(_first_key(r, _S_KEYS))
            if lo is None:
                lo = _fuzzy_pos(r, 'long')
            if sh is None:
                sh = _fuzzy_pos(r, 'short')
            if g in ("fiz", "yur") and lo is not None and sh is not None:
                _ts, _has_t = _row_ts(str(_first_key(r, _D_KEYS) or ""), str(_first_key(r, _T_KEYS) or ""))
                rows.append({"group": g, "long": abs(lo), "short": abs(sh), "ts": _ts, "has_time": _has_t,
                             "date": str(_first_key(r, _D_KEYS) or "")[:10], "time": str(_first_key(r, _T_KEYS) or ""),
                             "seq": int(_num_or_none(r.get("seqnum")) or 0),
                             "long_num": _num_or_none(_first_key(r, ("pos_long_num", "persons_long"))),
                             "short_num": _num_or_none(_first_key(r, ("pos_short_num", "persons_short")))})
    return rows, seen

def summarize_positions(rows: list[dict]) -> dict | None:
    """По группам: последняя запись, доля лонга, число участников, изменение нетто к предыдущему дню."""
    if not rows:
        return None
    out = {}
    asof = max(r["date"] for r in rows)
    for grp in ("fiz", "yur"):
        g = sorted((r for r in rows if r["group"] == grp), key=lambda r: (r["date"], r["time"], r["seq"]))
        if not g:
            continue
        last = g[-1]
        prev_days = [r for r in g if r["date"] < last["date"]]
        prev = prev_days[-1] if prev_days else None
        total = last["long"] + last["short"]
        pn = (last["long_num"] or 0) + (last["short_num"] or 0)
        out[grp] = {
            "long": last["long"], "short": last["short"], "net": last["long"] - last["short"],
            "long_share": (last["long"] / total * 100) if total else None,
            "long_num_share": (last["long_num"] / pn * 100) if (pn and last["long_num"] is not None) else None,
            "d_net": ((last["long"] - last["short"]) - (prev["long"] - prev["short"])) if prev else None,
            "date": last["date"],
        }
    return {"asof": asof, **out} if out else None

async def _iss_get(url: str, params: dict | None = None, headers: dict | None = None, timeout: float = 15):
    """(HTTP-статус, json или None, текст ошибки)."""
    try:
        async with _get_http_session().get(url, params=params, headers=headers,
                                           timeout=aiohttp.ClientTimeout(total=timeout)) as r:
            if r.status != 200:
                return r.status, None, f"HTTP {r.status}"
            try:
                return 200, await r.json(content_type=None), ""
            except Exception as e:
                return 200, None, f"ответ не JSON ({str(e)[:50]})"
    except Exception as e:
        return None, None, f"ошибка запроса: {str(e)[:80]}"

_forts_cache: dict[str, tuple[float, dict]] = {}
_forts_assets_cache: dict = {"ts": 0.0, "assets": set()}

async def _forts_asset_listing() -> set[str]:
    """Коды базовых активов, для которых биржа отдаёт открытые позиции (бесплатный список ISS)."""
    now = time.time()
    if now - _forts_assets_cache["ts"] < 6 * 3600 and _forts_assets_cache["assets"]:
        return _forts_assets_cache["assets"]
    st, data, err = await _iss_get("https://iss.moex.com/iss/statistics/engines/futures/markets/forts/openpositions.json",
                                   {"iss.meta": "off"})
    assets: set[str] = set()
    for recs in _iss_tables(data).values():
        for r in recs:
            for v in r.values():
                if isinstance(v, str) and 1 < len(v) <= 12:
                    assets.add(v.lower())
    _forts_assets_cache.update(ts=now, assets=assets)
    return assets

def _iss_error_message(data):
    """ISS при закрытом доступе кладёт текст в колонку error_message внутри блока. None - такой колонки нет,
    иначе текст (возможно, пустой)."""
    if not isinstance(data, dict):
        return None
    for name, blk in data.items():
        if isinstance(blk, dict) and isinstance(blk.get("columns"), list):
            cols = [str(c).lower() for c in blk["columns"]]
            if str(name).lower() == "error_message":          # вариант: отдельный блок error_message
                rows = blk.get("data") or []
                return " ".join(str(v) for v in rows[0] if v)[:200] if rows and isinstance(rows[0], (list, tuple)) else ""
            if "error_message" in cols:
                i = cols.index("error_message")
                rows = blk.get("data") or []
                if rows and isinstance(rows[0], (list, tuple)) and len(rows[0]) > i and rows[0][i]:
                    return str(rows[0][i]).strip()
                return ""
    return None

def _hist_merge(code: str, rows: list[dict]) -> list[dict]:
    """Копим дневные снимки позиций в Redis (30 дат): даже если биржа отдаёт только последний день, со второго дня
    работы видно изменение к вчерашнему (стрелки набирают/сбрасывают)."""
    try:
        key = f"moex:fh:{code}"
        raw = _rget(key)
        hist = json.loads(raw) if raw else {}
        for r in rows:
            if r.get("date") and not r.get("has_time"):
                hist.setdefault(r["date"], {})[r["group"]] = [r["long"], r["short"], r.get("long_num"), r.get("short_num")]
        for d in sorted(hist)[:-30]:
            hist.pop(d, None)
        _rset(key, json.dumps(hist))
        merged = []
        for d, groups in hist.items():
            for g, v in groups.items():
                ts, has_t = _row_ts(d, "")
                merged.append({"group": g, "long": v[0], "short": v[1], "ts": ts, "has_time": has_t, "date": d,
                               "time": "", "seq": 0, "long_num": v[2], "short_num": v[3]})
        return merged or rows
    except Exception as e:
        logger.debug(f"_hist_merge {code}: {e}")
        return rows

_forts_diag: dict[str, list[str]] = {}      # код -> что пробовали и чем кончилось (для /flowcheck)
_futoi_blocked: dict[str, float] = {}      # источник -> когда биржа ответила «доступ закрыт» (не долбим 6 часов)

async def fetch_forts_positions(code: str, assets: list[str]) -> dict:
    """Позиции физиков/юриков по контракту. Источники по порядку (первый сработавший):
       1) AlgoPack FUTOI, 5 мин, реальное время (платно, MOEX_ALGOPACK_TOKEN);
       2) (убрано) бесплатный ISS FUTOI отдаёт только данные старше 14 дней - для текущей картины бесполезен;
       3) бесплатная дневная таблица ISS (итог прошедших дней).
    Возвращает summarize_positions(...)+{'src','rows'} или {'error': ...}; подробности попыток - в _forts_diag[code]."""
    now = time.time()
    c = _forts_cache.get(code)
    if c and now - c[0] < (SENTIMENT_TTL if "rows" in c[1] else 120):      # неудачу помним недолго - чтобы быстро восстановиться
        return c[1]
    diag: list[str] = []
    today = datetime.now(timezone(timedelta(hours=3))).date()
    frm = (today - timedelta(days=7)).isoformat()
    result: dict | None = None
    codes = list(dict.fromkeys([code] + list(assets)))[:4]

    async def try_futoi(base: str, label: str, headers: dict | None):
        nonlocal result
        if time.time() - _futoi_blocked.get(label, 0) < 6 * 3600:
            diag.append(f"{label}: пропущено - биржа недавно ответила, что доступ закрыт (повтор через 6 ч)")
            return
        for cd in codes:
            st, data, err = await _iss_get(f"{base}/iss/analyticalproducts/futoi/securities/{cd}.json",
                                           {"from": frm, "till": today.isoformat(), "iss.meta": "off"}, headers, timeout=25)
            rows, seen = parse_forts_positions(data)
            summ = summarize_positions(rows)
            if summ:
                result = {**summ, "src": label, "rows": rows}
                diag.append(f"{label} {cd}: ОК, строк {len(rows)}")
                return
            em = _iss_error_message(data)
            if em is not None:           # биржа прямо пишет, что доступ закрыт (платная подписка) - остальные коды бессмысленны
                diag.append(f"{label}: доступ закрыт ({em[:110] or 'нужна подписка'})")
                _futoi_blocked[label] = time.time()
                return
            diag.append(f"{label} {cd}: {err or 'нет строк FIZ/YUR'}" + (f" [{'; '.join(seen)[:170]}]" if seen else ""))
            if st in (401, 403):        # доступа нет - остальные коды бессмысленны
                return

    if MOEX_ALGOPACK_TOKEN:
        await try_futoi("https://apim.moex.com", "AlgoPack (5 мин)", {"Authorization": f"Bearer {MOEX_ALGOPACK_TOKEN}"})
    # Бесплатный ISS FUTOI отвечает «Free users can't receive data for the last 14 days»: бесплатно только данные СТАРШЕ 14 дней.
    # Для текущей картины он бесполезен, поэтому не опрашиваем (экономим запросы) - только отмечаем в диагностике.
    diag.append("ISS FUTOI бесплатно: только данные старше 14 дней - не используется (внутридневные: AlgoPack)")
    if result is None:          # бесплатная дневная таблица
        listing = await _forts_asset_listing()
        cands = [a for a in assets if a.lower() in listing] or assets[:3]
        for asset in cands:
            url = f"https://iss.moex.com/iss/statistics/engines/futures/markets/forts/openpositions/{asset}.json"
            got, used = [], ""
            for label, params in (("диапазон дат", {"from": frm, "till": today.isoformat(), "iss.meta": "off"}),
                                  ("последний день", {"iss.meta": "off"})):
                st, data, err = await _iss_get(url, params)
                rows, seen = parse_forts_positions(data)
                if rows:
                    got, used = rows, label
                    break
                diag.append(f"ISS дневные {asset} ({label}): {err or 'нет FIZ/YUR'}" + (f" [{'; '.join(seen)[:170]}]" if seen else ""))
                if st in (401, 403, 404):
                    break
            if got:
                dates = sorted({r["date"] for r in got if r.get("date")})
                if len(dates) < 2 and dates:       # биржа отдала один день - пробуем взять предыдущие торговые дни параметром date=
                    d = datetime.fromisoformat(dates[-1]).date()
                    tried = 0
                    while tried < 4 and len(dates) < 2:
                        d -= timedelta(days=1)
                        if d.weekday() >= 5:
                            continue
                        tried += 1
                        _st2, data2, _e2 = await _iss_get(url, {"date": d.isoformat(), "iss.meta": "off"})
                        rows2, _s2 = parse_forts_positions(data2)
                        new = [r for r in rows2 if r.get("date") and r["date"] not in dates]
                        if new:
                            got += new
                            dates = sorted({r["date"] for r in got if r.get("date")})
                            used += " + date="
                            break
                        if rows2:                   # сервер вернул тот же день: параметр date= не поддерживается
                            break
                got = _hist_merge(code, got)        # + накопленная история (если за один день данных мало)
                summ = summarize_positions(got)
                if summ:
                    nd = len({r["date"] for r in got if r.get("date")})
                    result = {**summ, "src": "MOEX, дневные (по закрытию)", "rows": got}
                    diag.append(f"ISS дневные {asset}: ОК, строк {len(got)}, дат {nd} ({used})")
                    break
            if result:
                break

    _forts_diag[code] = diag
    out = result if result else {"error": "; ".join(diag[-2:])[:240] or "нет данных"}
    _forts_cache[code] = (now, out)
    return out

# --- ширина рынка и тренд индекса (считает сам бот) ----------------------------
async def _ticker_closes(figi: str, n: int = 25):
    """[(дата, close)] по будням, старые -> новые. Выходные свечи не берём (см. _ticker_day_change)."""
    try:
        df = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_DAY", n)
        if df is None or len(df) < 3:
            return None
        if "timestamp" in df.columns:
            msk = pd.to_datetime(df["timestamp"], utc=True).dt.tz_convert("Europe/Moscow")
            keep = (msk.dt.weekday < 5).values
            df, msk = df[keep], msk[keep]
            return [(d.date(), float(c)) for d, c in zip(msk, df["close"])]
        return [(None, float(c)) for c in df["close"]]
    except Exception:
        return None

def _sentiment_universe(limit: int = 60) -> list[str]:
    """Бумаги для ширины рынка: ватчлист пользователя, при нехватке - дополняем из MOEX_STOCKS."""
    try:
        wl = [t for t in load_watchlist() if t in MOEX_STOCKS and MOEX_STOCKS[t][0]]
    except Exception:
        wl = []
    if len(wl) < 30:
        wl += [t for t, v in MOEX_STOCKS.items() if v[0] and t not in wl]
    return wl[:limit]

async def compute_market_breadth(tickers: list[str]) -> dict:
    sem = asyncio.Semaphore(6)

    async def one(t: str):
        async with sem:
            try:
                return t, await asyncio.wait_for(_ticker_closes(MOEX_STOCKS[t][0]), timeout=90)
            except Exception:
                return t, None

    res = await asyncio.gather(*[one(t) for t in tickers])
    n = up = down = above = highs = lows = 0
    chg_sum = 0.0
    dates: list = []
    for t, closes in res:
        if not closes or len(closes) < 21:
            continue
        vals = [c for _, c in closes]
        last, prev = vals[-1], vals[-2]
        if prev <= 0:
            continue
        n += 1
        chg = (last / prev - 1) * 100
        chg_sum += chg
        up += chg > 0
        down += chg < 0
        above += last > sum(vals[-20:]) / 20
        window = vals[-21:-1]
        highs += last >= max(window)
        lows += last <= min(window)
        if closes[-1][0]:
            dates.append(closes[-1][0])
    if n < 20:
        return {"error": f"мало данных: свечи получены только по {n} из {len(tickers)} бумаг"}
    return {"n": n, "up_pct": up / n * 100, "down_pct": down / n * 100, "above_pct": above / n * 100,
            "highs": highs, "lows": lows, "avg_chg": chg_sum / n,
            "asof": max(set(dates), key=dates.count) if dates else None}

async def compute_index_trend() -> dict | None:
    try:
        df = await fetch_imoex_index_candles(days=130, interval=24)
        if df is None or len(df) < 51:
            return None
        v = [float(x) for x in df["close"]]
        last = v[-1]
        return {"last": last, "sma20": sum(v[-20:]) / 20, "sma50": sum(v[-50:]) / 50,
                "chg5": (last / v[-6] - 1) * 100, "chg20": (last / v[-21] - 1) * 100}
    except Exception:
        return None

def sentiment_score(breadth: dict | None, index: dict | None) -> float | None:
    """0..100: 50 = баланс, выше - быки. Ширина рынка 60%, тренд индекса 40% (если чего-то нет - остаток переоценивается)."""
    parts = []
    if breadth and "error" not in breadth:
        hl = 50.0 if (breadth["highs"] + breadth["lows"]) == 0 else breadth["highs"] / (breadth["highs"] + breadth["lows"]) * 100
        parts.append((0.6, 0.4 * breadth["up_pct"] + 0.4 * breadth["above_pct"] + 0.2 * hl))
    if index:
        parts.append((0.4, 35 * (index["last"] > index["sma20"]) + 35 * (index["last"] > index["sma50"]) + 30 * (index["chg5"] > 0)))
    if not parts:
        return None
    w = sum(p[0] for p in parts)
    return sum(p[0] * p[1] for p in parts) / w

def _sentiment_label(score: float | None) -> str:
    if score is None:
        return "⚪ Недостаточно данных"
    if score >= 62:
        return "🟢 Преобладают быки"
    if score <= 38:
        return "🔴 Преобладают медведи"
    return "⚪ Баланс, явного перевеса нет"

def _side(share: float | None) -> str:
    if share is None:
        return "-"
    return f"{share:.0f}% в лонге" if share >= 50 else f"{100 - share:.0f}% в шорте"

def format_sentiment(breadth, index, forts: list[tuple], score) -> str:
    L = [f"📊 <b>Кто преобладает на рынке РФ</b>", f"<b>{_sentiment_label(score)}</b>" + (f" (индекс {score:.0f}/100)" if score is not None else ""), ""]
    L.append("🔹 <b>Ширина рынка (акции)</b>")
    if breadth and "error" not in breadth:
        d = f", сессия {breadth['asof']:%d.%m}" if breadth.get("asof") else ""
        L += [f"• выросли {breadth['up_pct']:.0f}%, упали {breadth['down_pct']:.0f}% ({breadth['n']} бумаг{d})",
              f"• выше 20-дневной средней: {breadth['above_pct']:.0f}%",
              f"• 20-дневные максимумы / минимумы: {breadth['highs']} / {breadth['lows']}",
              f"• средний ход бумаги: {breadth['avg_chg']:+.2f}%"]
    else:
        L.append(f"• нет данных ({esc((breadth or {}).get('error', 'ошибка'))})")
    L += ["", "🔹 <b>Индекс МосБиржи</b>"]
    if index:
        L += [f"• {'выше' if index['last'] > index['sma20'] else 'ниже'} средней 20 дн. и {'выше' if index['last'] > index['sma50'] else 'ниже'} средней 50 дн.",
              f"• за 5 дней {index['chg5']:+.1f}%, за 20 дней {index['chg20']:+.1f}%"]
    else:
        L.append("• нет данных")
    L += ["", "🔹 <b>Срочный рынок: позиции по фьючерсам</b> (физики = розница, юрики = крупные игроки)"]
    ok = [(c, n, s) for c, n, s in forts if s and "error" not in s]
    bad = [(c, n, s) for c, n, s in forts if not s or "error" in s]
    stock_fiz = []
    for code, name, s in ok:
        fz, yr = s.get("fiz"), s.get("yur")
        parts = []
        if fz:
            parts.append(f"физики {_side(fz['long_share'])}" + (f" (по числу участников {_side(fz['long_num_share'])})" if fz.get("long_num_share") is not None else ""))
            if fz.get("d_net") is not None:
                parts.append(f"нетто {fz['d_net']:+,.0f} за день".replace(",", " "))
        if yr:
            parts.append(f"юрики {_side(yr['long_share'])}")
        L.append(f"• <b>{esc(name)}</b>: " + "; ".join(parts))
        if code in SENTIMENT_STOCK_CODES and fz and fz.get("long_share") is not None:
            stock_fiz.append(fz["long_share"])
    if ok:
        L.append(f"<i>данные: {esc(ok[0][2].get('src', ''))}, на {esc(str(ok[0][2].get('asof', ''))[:10])}</i>")
    if stock_fiz:
        avg = sum(stock_fiz) / len(stock_fiz)
        if avg >= 70 or avg <= 30:
            L.append(f"⚠️ Розница по фондовым фьючерсам сильно перекошена ({_side(avg)}). Такие перекосы трейдеры часто "
                     f"читают как контр-индикатор, но это наблюдение, а не сигнал.")
        else:
            L.append(f"Розница по фондовым фьючерсам в среднем {_side(avg)}: явного перекоса нет.")
    if bad:
        L.append("")
        L.append(f"⚠️ Нет данных по: {', '.join(c for c, _, _ in bad)}")
        reasons = {(s or {}).get('error', '') for _, _, s in bad if s}
        L.append(f"<i>{esc(next(iter(sorted(r for r in reasons if r)), 'нет ответа')[:300])}</i>")
        if not ok:
            L.append("<i>Официальные позиции физ/юр сейчас не получены. Внутридневные - по подписке AlgoPack "
                     "(MOEX_ALGOPACK_TOKEN); бесплатно биржа публикует итоги дня (после вечернего клиринга). "
                     "Давление покупателей/продавцов по свечам и стакану - в /longshort и /flow. Диагностика: /flowcheck.</i>")
    L += ["", "<i>Это описание распределения сил, а не прогноз и не торговый сигнал. Ширина рынка считается по "
              "дневным свечам, фьючерсные позиции публикует биржа с задержкой.</i>"]
    return "\n".join(L)[:3900]

_sentiment_cache: dict = {"ts": 0.0, "text": ""}

async def build_sentiment_report(force: bool = False) -> str:
    now = time.time()
    if not force and _sentiment_cache["text"] and now - _sentiment_cache["ts"] < SENTIMENT_TTL:
        return _sentiment_cache["text"]
    breadth_t = compute_market_breadth(_sentiment_universe())
    index_t = compute_index_trend()
    forts_t = [fetch_forts_positions(code, assets) for code, _, assets in SENTIMENT_FORTS]
    res = await asyncio.gather(breadth_t, index_t, *forts_t, return_exceptions=True)
    breadth = res[0] if isinstance(res[0], dict) else {"error": str(res[0])[:100]}
    index = res[1] if isinstance(res[1], dict) else None
    forts = []
    for (code, name, _), r in zip(SENTIMENT_FORTS, res[2:]):
        forts.append((code, name, r if isinstance(r, dict) else {"error": str(r)[:100]}))
    text = format_sentiment(breadth, index, forts, sentiment_score(breadth, index))
    _sentiment_cache.update(ts=now, text=text)
    return text

# ============================================================================
# 📋 ЛОНГИ/ШОРТЫ (ФИЗ и ЮР) и ПОКУПКИ/ПРОДАЖИ: интерактивная таблица  индекс -> сектора -> акции
# ============================================================================
# /sentiment (/longshort) - позиции физических и юридических лиц: кто лонгует, кто шортит;
# /flow      (/buysell)   - что преобладает в акциях: покупки или продажи.
# Таймфреймы 1ч / 4ч / 1д переключаются кнопками, сектор и акцию можно открыть из таблицы.
#
# ЧЕСТНО О ДАННЫХ (проверено по документации биржи и T-Invest API):
#  * Разбивка на физ./юр. лиц публикуется ТОЛЬКО по фьючерсам (открытые позиции FIZ/YUR). По самим акциям
#    биржа даёт лишь общую долю физлиц в обороте за месяц, по тикерам - нет. Поэтому "ФИЗ/ЮР" по индексу, сектору
#    и акции берётся из фьючерса на индекс/акцию. Для бумаги без фьючерса показываем "-".
#  * Изменение за 1ч и 4ч возможно только по внутридневным данным (5 минут) - это платный AlgoPack
#    (MOEX_ALGOPACK_TOKEN). Бесплатная дневная таблица даёт сравнение со вчерашним днём (1д).
#  * Покупки/продажи в акциях (без разбивки на физ/юр): оценка по часовым свечам (где закрылась свеча внутри
#    диапазона, взвешено оборотом); для часа по отдельной акции - реальные сделки с направлением (GetLastTrades).
FLOW_TFS = {"1h": ("1ч", 60), "4h": ("4ч", 240), "1d": ("1д", 1440)}
FLOW_TTL = 600
FLOW_FUT_EXCEPTIONS = {"SBER": "SBRF", "SBERP": "SBPR", "GAZP": "GAZR", "NVTK": "NOTK", "SNGS": "SNGR", "SNGSP": "SGZH",
                       "TATNP": "TATP", "MTSS": "MTSI", "T": "TCSI", "TCSG": "TCSI", "TRNFP": "TRNF", "YDEX": "YNDF",
                       "YNDX": "YNDF", "X5": "FIVE"}   # тикер акции -> код базового актива фьючерса (если он не совпадает с тикером)
# запасные варианты кода: подбираем тот, что реально есть в списке биржи (неверная догадка ничего не ломает - просто не найдётся)
FLOW_FUT_ALT = {"SBERP": ["SBPR", "SBRF"], "SNGS": ["SNGR", "SNGS"], "SNGSP": ["SGZH", "SNGP"], "YDEX": ["YNDF", "YDEX", "YNDX"],
                "YNDX": ["YNDF", "YNDX"], "T": ["TCSI", "TCSG", "T"], "TCSG": ["TCSI", "TCSG"], "MTSS": ["MTSI", "MTSS"],
                "NVTK": ["NOTK", "NVTK"], "TRNFP": ["TRNF", "TRNFP"], "TATNP": ["TATP", "TATNP"], "X5": ["FIVE", "X5"]}
# акции, по которым на срочном рынке МосБиржи есть фьючерсы (сверяются со списком ISS, если он доступен)
FLOW_STOCK_FUTURES = ["SBER", "GAZP", "LKOH", "VTBR", "ROSN", "GMKN", "MGNT", "YDEX", "TATN", "SNGS", "NVTK", "AFLT",
                      "ALRS", "CHMF", "MAGN", "MTSS", "PLZL", "MOEX", "OZON", "T", "PIKK", "HYDR", "IRAO", "FEES",
                      "NLMK", "RUAL", "TRNFP", "AFKS", "SMLT", "POSI", "FLOT", "PHOR", "RTKM", "SIBN", "CBOM", "BSPB"]
FLOW_CORE_FUTURES = FLOW_STOCK_FUTURES[:12]    # если список ISS недоступен - пробуем только самые ликвидные
FLOW_INDEX_FUT = [("MX", "Индекс МосБиржи", ["MIX", "MXI", "MX", "IMOEXF"]), ("RI", "Индекс РТС", ["RTS", "RI"])]

def _row_ts(date_s: str, time_s: str):
    """(datetime, есть_ли_время) из даты 'YYYY-MM-DD' и времени 'HH:MM[:SS]'."""
    try:
        base = datetime.strptime((date_s or "")[:10], "%Y-%m-%d")
    except ValueError:
        return None, False
    m = re.match(r"\s*(\d{1,2}):(\d{2})(?::(\d{2}))?", time_s or "")
    if m:
        return base.replace(hour=int(m.group(1)), minute=int(m.group(2)), second=int(m.group(3) or 0)), True
    return base, False

def positions_tf(rows: list[dict], tf_min: int) -> dict | None:
    """Позиции ФИЗ/ЮР сейчас и их изменение за tf_min минут:
    {'fiz': {...}, 'yur': {...}, 'intraday': bool, 'asof': datetime}. Поля группы: long, short, net, long_share,
    long_num_share, avail (есть ли с чем сравнивать), d_net, d_long, d_short, d_share (п.п.).
    1д - к последнему снимку предыдущего дня (работает и по дневным данным); 1ч/4ч - только по внутридневным данным."""
    out, asof, intraday_any, fallback_any = {}, None, False, False
    for grp in ("fiz", "yur"):
        fallback = False
        g = sorted((r for r in rows if r["group"] == grp and r.get("ts")), key=lambda r: (r["ts"], r["seq"]))
        if not g:
            continue
        last = g[-1]
        same_day = [r for r in g if r["ts"].date() == last["ts"].date()]
        intraday = bool(last.get("has_time")) and len({r["ts"] for r in same_day}) > 1
        intraday_any = intraday_any or intraday
        base = None
        if tf_min >= 1440:
            prev_days = [r for r in g if r["ts"].date() < last["ts"].date()]
            base = prev_days[-1] if prev_days else None
        elif not intraday:
            # данные только дневные (нет внутридневных): честно сравниваем с прошлым днём, помечаем fallback_1d
            prev_days = [r for r in g if r["ts"].date() < last["ts"].date()]
            base = prev_days[-1] if prev_days else None
            fallback = base is not None
        elif intraday:
            earlier = [r for r in g if r["ts"] <= last["ts"] - timedelta(minutes=tf_min)]
            # слишком старая точка (выходные, ночь) - это уже не "изменение за час"
            if earlier and last["ts"] - earlier[-1]["ts"] <= timedelta(minutes=tf_min * 1.5):
                base = earlier[-1]
        tot = last["long"] + last["short"]
        pn = (last["long_num"] or 0) + (last["short_num"] or 0)
        d = {"long": last["long"], "short": last["short"], "net": last["long"] - last["short"],
             "long_share": (last["long"] / tot * 100) if tot else None,
             "long_num_share": (last["long_num"] / pn * 100) if (pn and last["long_num"] is not None) else None,
             "avail": base is not None, "gross": tot}
        if base is not None:
            btot = base["long"] + base["short"]
            d.update(d_net=d["net"] - (base["long"] - base["short"]), d_long=last["long"] - base["long"],
                     d_short=last["short"] - base["short"],
                     d_share=(d["long_share"] - base["long"] / btot * 100) if (btot and d["long_share"] is not None) else None)
        out[grp] = d
        fallback_any = fallback_any or (fallback and tf_min < 1440)
        asof = max(asof, last["ts"]) if asof else last["ts"]
    return {**out, "intraday": intraday_any, "asof": asof, "fallback_1d": fallback_any} if out else None

def _arrow(d: dict | None) -> str:
    """▲ - нетто-позиция выросла (покупают), ▼ - снизилась (продают), ► - без изменений, · - нет данных."""
    if not d or not d.get("avail") or d.get("d_net") is None:
        return "·"
    thr = 0.002 * (d.get("gross") or 0)
    return "▲" if d["d_net"] > thr else ("▼" if d["d_net"] < -thr else "►")

def _who_does(d: dict | None) -> str:
    """Человеческая расшифровка: кто набирает/сокращает лонг и шорт."""
    if not d or not d.get("avail"):
        return "изменение недоступно"
    def part(delta, word):
        if delta is None or abs(delta) < 0.002 * (d.get("gross") or 1):
            return None
        return f"{'набрали' if delta > 0 else 'сократили'} {word} {abs(delta):,.0f}".replace(",", " ")
    parts = [p for p in (part(d.get("d_long"), "лонг"), part(d.get("d_short"), "шорт")) if p]
    return "; ".join(parts) if parts else "позиции почти не менялись"

def _bias(d: dict | None) -> str:
    if not d or d.get("long_share") is None:
        return "нет данных"
    return f"лонг {d['long_share']:.0f}% / шорт {100 - d['long_share']:.0f}%"

def candle_pressure(df, tf_key: str) -> dict | None:
    """Оценка давления покупок/продаж по часовым свечам за окно таймфрейма (без разбивки на физ/юр).
    Доля 'покупательского' объёма свечи = где закрытие внутри диапазона (close у high -> 100%, у low -> 0%),
    взвешено оборотом (close*volume). 1ч - последняя свеча, 4ч - последние 4, 1д - вся последняя сессия."""
    if df is None or len(df) < 1:
        return None
    ts = pd.to_datetime(df["timestamp"], utc=True).dt.tz_convert("Europe/Moscow")
    keep = (ts.dt.weekday < 5).values
    d, ts = df[keep], ts[keep]
    if len(d) == 0:
        return None
    if tf_key == "1h":
        sel = d.tail(1)
    elif tf_key == "4h":
        sel = d.tail(4)
    else:
        sel = d[(ts.dt.date == ts.iloc[-1].date()).values]
    rng = sel["high"] - sel["low"]
    frac = ((sel["close"] - sel["low"]) / rng).where(rng > 0, 0.5)
    val = sel["close"] * sel["volume"]
    tot = float(val.sum())
    if tot <= 0:
        return None
    op = float(sel["open"].iloc[0])
    return {"buy_pct": float((frac * val).sum()) / tot * 100, "val": tot,
            "chg": (float(sel["close"].iloc[-1]) / op - 1) * 100 if op else 0.0,
            "asof": ts.iloc[-1], "n": int(len(sel))}

def aggregate_pressure(items: list) -> dict | None:
    items = [p for p in items if p]
    if not items:
        return None
    tot = sum(p["val"] for p in items)
    return {"buy_pct": sum(p["val"] * p["buy_pct"] / 100 for p in items) / tot * 100 if tot else 50.0,
            "val": tot, "n": len(items), "chg": sum(p["chg"] for p in items) / len(items)}

_trade_err: dict = {}      # последняя причина сбоя GetLastTrades (для /flowcheck)

async def fetch_trade_flow(figi: str) -> dict | None:
    """Реальные обезличенные сделки за последний час (GetLastTrades): покупки и продажи по направлению сделки."""
    key = f"flow_trades_{figi}"
    now = time.time()
    if key in _cache and now - _cache[key]["ts"] < 60:
        return _cache[key]["df"]
    t_to = datetime.now(timezone.utc).replace(tzinfo=None)
    body = {"instrumentId": figi, "from": (t_to - timedelta(hours=1)).strftime("%Y-%m-%dT%H:%M:%SZ"),
            "to": t_to.strftime("%Y-%m-%dT%H:%M:%SZ"), "tradeSource": "TRADE_SOURCE_EXCHANGE"}
    try:
        await _tinkoff_rate_limiter.acquire()
        async with _get_http_session().post(
                f"{TINKOFF_API}/tinkoff.public.invest.api.contract.v1.MarketDataService/GetLastTrades",
                headers=_tinkoff_headers(), json=body) as r:
            if r.status != 200:
                try:
                    _trade_err["last"] = f"HTTP {r.status}: {(await r.text())[:110]}"
                except Exception:
                    _trade_err["last"] = f"HTTP {r.status}"
                return None
            data = await r.json()
    except Exception as e:
        _trade_err["last"] = str(e)[:110] or type(e).__name__
        logger.debug(f"fetch_trade_flow {figi}: {e}")
        return None
    buy_v = sell_v = buy_q = sell_q = 0.0
    n = 0
    for tr in data.get("trades", []) or []:
        try:
            p = tr["price"]
            price = float(p.get("units", 0)) + float(p.get("nano", 0)) / 1e9
            q = float(tr.get("quantity", 0))
        except (KeyError, TypeError, ValueError):
            continue
        if "BUY" in str(tr.get("direction", "")):
            buy_v += price * q
            buy_q += q
            n += 1
        elif "SELL" in str(tr.get("direction", "")):
            sell_v += price * q
            sell_q += q
            n += 1
    res = {"buy_val": buy_v, "sell_val": sell_v, "buy_lots": buy_q, "sell_lots": sell_q, "n": n,
           "buy_pct": (buy_v / (buy_v + sell_v) * 100) if (buy_v + sell_v) > 0 else None}
    _cache[key] = {"df": res, "ts": now}
    return res

# --- стакан (T-Invest GetOrderBook): моментальный снимок, без задержки ----------------------------------------
def _quot(p) -> float:
    try:
        return float(p.get("units", 0)) + float(p.get("nano", 0)) / 1e9
    except Exception:
        return 0.0

def orderbook_stats(data) -> dict:
    """Сводка по стакану: доля заявок на покупку (в лотах) по всей глубине и по 5 лучшим уровням, спред, крупнейшие
    «стены». {'empty': True} - стакан пуст (биржа закрыта / нет заявок)."""
    if not isinstance(data, dict):
        return {"empty": True}
    def levels(arr):
        out = []
        for x in arr or []:
            try:
                q = float(x.get("quantity", 0))
                p = _quot(x.get("price") or {})
                if q > 0 and p > 0:
                    out.append((p, q))
            except Exception:
                continue
        return out
    bids = sorted(levels(data.get("bids")), key=lambda z: -z[0])
    asks = sorted(levels(data.get("asks")), key=lambda z: z[0])
    if not bids or not asks:
        return {"empty": True}
    bq, aq = sum(q for _, q in bids), sum(q for _, q in asks)
    b5, a5 = sum(q for _, q in bids[:5]), sum(q for _, q in asks[:5])
    best_bid, best_ask = bids[0][0], asks[0][0]
    mid = (best_bid + best_ask) / 2
    wb = max(bids, key=lambda z: z[1])
    wa = max(asks, key=lambda z: z[1])
    return {"bid_share": bq / (bq + aq) * 100, "bid_share5": b5 / (b5 + a5) * 100 if (b5 + a5) else None,
            "bid_q": bq, "ask_q": aq, "best_bid": best_bid, "best_ask": best_ask,
            "spread_pct": (best_ask - best_bid) / mid * 100 if mid else None,
            "wall_bid": (wb[0], wb[1], (best_bid - wb[0]) / mid * 100), "wall_ask": (wa[0], wa[1], (wa[0] - best_ask) / mid * 100),
            "levels": min(len(bids), len(asks))}

async def fetch_orderbook_stats(figi: str, depth: int = 20) -> dict | None:
    key = f"flow_book_{figi}"
    now = time.time()
    if key in _cache and now - _cache[key]["ts"] < 45:
        return _cache[key]["df"]
    try:
        await _tinkoff_rate_limiter.acquire()
        async with _get_http_session().post(
                f"{TINKOFF_API}/tinkoff.public.invest.api.contract.v1.MarketDataService/GetOrderBook",
                headers=_tinkoff_headers(), json={"instrumentId": figi, "depth": depth}) as r:
            if r.status != 200:
                return None
            data = await r.json()
    except Exception as e:
        logger.debug(f"fetch_orderbook_stats {figi}: {e}")
        return None
    res = orderbook_stats(data)
    _cache[key] = {"df": res, "ts": now}
    return res

# --- загрузка данных (один раз на 10 минут, дальше навигация по таблице мгновенная) --------------------------
_flow_data: dict = {"ts": 0.0, "candles": {}, "pos": {}, "books": {}, "universe": [], "cov": {}}
FLOW_BOOK_TICKERS = ["SBER", "GAZP", "LKOH", "ROSN", "GMKN", "VTBR", "NVTK", "TATN", "SNGS", "YDEX", "MGNT", "PLZL",
                     "CHMF", "NLMK", "MTSS", "MOEX", "ALRS", "T", "AFLT", "OZON"]    # ликвидные: по ним берём стакан
_flow_lock = asyncio.Lock()
# двухбуквенные коды внутридневного futoi (AlgoPack) для самых ликвидных акций; для остальных пробуем код актива и тикер
FLOW_FUTOI_CODES = {"SBER": "SR", "GAZP": "GZ", "LKOH": "LK", "VTBR": "VB", "ROSN": "RN", "GMKN": "GM", "MGNT": "MG"}

def _stock_fut_codes(t: str) -> list[str]:
    """Возможные коды базового актива фьючерса на акцию (для сверки со списком биржи)."""
    return list(dict.fromkeys(list(FLOW_FUT_ALT.get(t) or []) + [FLOW_FUT_EXCEPTIONS.get(t, t), t]))

def _stock_fut_assets(t: str) -> list[str]:
    extra = [FLOW_FUTOI_CODES[t]] if t in FLOW_FUTOI_CODES else []
    return list(dict.fromkeys(_stock_fut_codes(t) + extra))

def _fut_match(t: str):
    """Код фьючерса на акцию, найденный в списке биржи (или None)."""
    listing = _forts_assets_cache.get("assets") or set()
    return next((a for a in _stock_fut_codes(t) if a.lower() in listing), None)

async def _flow_stock_futures() -> list[str]:
    """Акции, по которым на МосБирже есть фьючерс: по списку ISS, а если он недоступен - только самые ликвидные."""
    listing = await _forts_asset_listing()
    if listing:
        return [t for t in FLOW_STOCK_FUTURES if t in MOEX_STOCKS and any(a.lower() in listing for a in _stock_fut_codes(t))]
    return [t for t in FLOW_CORE_FUTURES if t in MOEX_STOCKS]

async def ensure_flow_data(force: bool = False) -> dict:
    async with _flow_lock:
        now = time.time()
        if not force and _flow_data["candles"] and now - _flow_data["ts"] < FLOW_TTL:
            return _flow_data["cov"]
        universe = _sentiment_universe(70)
        stock_futs = await _flow_stock_futures()
        sem = asyncio.Semaphore(6)

        async def load_candles(t: str):
            async with sem:
                try:
                    return ("c", t, await fetch_candles_tinkoff(MOEX_STOCKS[t][0], "CANDLE_INTERVAL_HOUR", 60))
                except Exception:
                    return ("c", t, None)

        async def load_pos(key: str, assets: list[str]):
            async with sem:
                try:
                    return ("p", key, await fetch_forts_positions(key, assets))
                except Exception as e:
                    return ("p", key, {"error": str(e)[:100]})

        async def load_book(t: str):
            async with sem:
                try:
                    return ("b", t, await fetch_orderbook_stats(MOEX_STOCKS[t][0]))
                except Exception:
                    return ("b", t, None)

        jobs = [asyncio.ensure_future(load_candles(t)) for t in universe]
        jobs += [asyncio.ensure_future(load_book(t)) for t in FLOW_BOOK_TICKERS if t in MOEX_STOCKS]
        jobs += [asyncio.ensure_future(load_pos(code, assets)) for code, _, assets in FLOW_INDEX_FUT]
        jobs += [asyncio.ensure_future(load_pos(t, _stock_fut_assets(t))) for t in stock_futs]
        done, pending = await asyncio.wait(jobs, timeout=150)
        for p in pending:
            p.cancel()
        candles, pos, books = {}, {}, {}
        for d in done:
            try:
                kind, key, val = d.result()
            except Exception:
                continue
            if kind == "c" and val is not None:
                candles[key] = val
            elif kind == "p" and val:
                pos[key] = val
            elif kind == "b" and val is not None:
                books[key] = val
        pos_ok = sum(1 for v in pos.values() if v and "rows" in v)
        _flow_data.update(ts=now, candles=candles, pos=pos, books=books, universe=universe, cov={
            "candles": len(candles), "universe": len(universe), "pos_ok": pos_ok, "pos_total": len(pos),
            "books": sum(1 for v in books.values() if v and not v.get("empty")),
            "intraday": any(positions_tf(v["rows"], 60) and positions_tf(v["rows"], 60)["intraday"]
                            for v in pos.values() if v and "rows" in v)})
        return _flow_data["cov"]

# --- агрегаты --------------------------------------------------------------------------------------------
def _fpos(key: str, tf: str):
    r = _flow_data["pos"].get(key)
    return positions_tf(r["rows"], FLOW_TFS[tf][1]) if r and "rows" in r else None

def _fpress(t: str, tf: str):
    return candle_pressure(_flow_data["candles"].get(t), tf)

def _sector_members(sector: str) -> list[str]:
    """Бумаги сектора, по которым есть хоть какие-то данные (свечи или фьючерс)."""
    return [t for t, v in MOEX_STOCKS.items() if v[2] == sector and (t in _flow_data["candles"] or t in _flow_data["pos"])]

def _group_agg(items: list[dict], grp: str, tf: str) -> dict | None:
    gs = [p[grp] for p in items if grp in p]
    shares = [g["long_share"] for g in gs if g["long_share"] is not None]
    if not shares:
        return None
    ups = sum(1 for g in gs if _arrow(g) == "▲")
    downs = sum(1 for g in gs if _arrow(g) == "▼")
    known = any(g.get("avail") for g in gs)
    return {"long_share": sum(shares) / len(shares), "n": len(gs), "n_net_long": sum(1 for g in gs if g["net"] > 0),
            "arrow": ("·" if not known else "▲" if ups > downs else "▼" if downs > ups else "►"), "avail": known}

def sector_positions(sector: str, tf: str) -> dict:
    items = [p for p in (_fpos(t, tf) for t in _sector_members(sector)) if p]
    return {"n": len(items), "fiz": _group_agg(items, "fiz", tf), "yur": _group_agg(items, "yur", tf)}

def sector_pressure(sector: str, tf: str):
    return aggregate_pressure([_fpress(t, tf) for t in _sector_members(sector)])

def index_pressure(tf: str):
    return aggregate_pressure([_fpress(t, tf) for t in _flow_data["candles"]])

def _index_pos(tf: str):
    for code, name, _ in FLOW_INDEX_FUT:
        p = _fpos(code, tf)
        if p:
            return code, name, p
    return None, None, None

# --- отображение -----------------------------------------------------------------------------------------
def _c_pos(g: dict | None) -> str:
    """Ячейка 'доля лонга + стрелка' и для одной бумаги, и для агрегата сектора."""
    if not g or g.get("long_share") is None:
        return "  - "
    arr = g["arrow"] if "arrow" in g else _arrow(g)
    return f"{g['long_share']:>3.0f}{arr}"

def _c_buy(p: dict | None) -> str:
    return "  - " if not p else f"{p['buy_pct']:>3.0f}%"

def _c_chg(p: dict | None) -> str:
    return "   - " if not p else f"{p['chg']:>+5.1f}"

def _money(v: float) -> str:
    return f"{v / 1e9:.1f} млрд ₽" if v >= 1e9 else f"{v / 1e6:.0f} млн ₽"

def _pre(lines: list[str]) -> str:
    return "<pre>" + esc("\n".join(lines)) + "</pre>"

def _session_note(asof) -> str:
    try:
        d = asof.date() if hasattr(asof, "date") else None
        if d and d != datetime.now(timezone(timedelta(hours=3))).date():
            return f"<i>Биржа сегодня не торгует - показана последняя сессия {d:%d.%m}.</i>"
    except Exception:
        pass
    return ""

def _flow_keyboard(mode: str, tf: str, view: str, items: list[tuple[str, str]] | None = None,
                   back: list[tuple[str, str]] | None = None) -> "InlineKeyboardMarkup":
    """items - кнопки выбора (подпись, view), back - кнопки возврата."""
    rows = [[InlineKeyboardButton(("✓ " if k == tf else "") + FLOW_TFS[k][0], callback_data=f"fl:{mode}:{k}:{view}") for k in FLOW_TFS],
            [InlineKeyboardButton(("✓ " if mode == "p" else "") + "📈 Лонги/шорты", callback_data=f"fl:p:{tf}:{view}"),
             InlineKeyboardButton(("✓ " if mode == "f" else "") + "💹 Покупки/продажи", callback_data=f"fl:f:{tf}:{view}")]]
    if items:
        per = 3 if view == "m" else 4
        row = []
        for label, v in items:
            row.append(InlineKeyboardButton(label[:11], callback_data=f"fl:{mode}:{tf}:{v}"))
            if len(row) == per:
                rows.append(row)
                row = []
        if row:
            rows.append(row)
    if back:
        rows.append([InlineKeyboardButton(label, callback_data=f"fl:{mode}:{tf}:{v}") for label, v in back])
    return InlineKeyboardMarkup(rows)

def _legend(mode: str, tf: str) -> str:
    name = FLOW_TFS[tf][0]
    if mode == "p" and _have_pos():
        return (f"<i>ФИЗ/ЮР - доля лонга в позициях физ./юр. лиц по фьючерсам (остальное - шорт). "
                f"▲ - за {name} нетто-позиция растёт (набирают), ▼ - падает, ► - без изменений, · - нет данных. "
                f"бум - сколько бумаг сектора с данными по фьючерсам.</i>")
    base = (f"<i>Пок% - доля покупок в обороте (по свечам за {name}: где закрылась свеча внутри диапазона, взвешено оборотом). "
            f"Ст% - доля заявок на ПОКУПКУ в стакане (20 уровней, снимок прямо сейчас; только ликвидные бумаги). "
            f"ΔЦ - ход цены за {name}.")
    if _have_pos():
        base += f" ФИЗ/ЮР - кто покупает (▲) или продаёт (▼) фьючерсы за {name}."
    return base + "</i>"

def _flow_reason() -> str:
    errs = [str(v.get("error")) for v in _flow_data["pos"].values() if isinstance(v, dict) and v.get("error")]
    if not errs:
        return "биржа не вернула позиции"
    from collections import Counter
    return Counter(errs).most_common(1)[0][0][:130]

def _have_pos() -> bool:
    return _flow_data["cov"].get("pos_ok", 0) > 0

def _market_note() -> str:
    """Данные живые или по закрытию прошедшей сессии - чтобы не гадать, что показано."""
    msk_tz = timezone(timedelta(hours=3))
    asof = None
    for df in _flow_data["candles"].values():
        try:
            ts = pd.to_datetime(df["timestamp"], utc=True).dt.tz_convert("Europe/Moscow")
            ts = ts[ts.dt.weekday < 5]
            if len(ts):
                d = ts.iloc[-1]
                asof = d if (asof is None or d > asof) else asof
        except Exception:
            continue
    if asof is None:
        return ""
    now = datetime.now(msk_tz)
    mins = now.hour * 60 + now.minute
    live = now.weekday() < 5 and 10 * 60 <= mins <= 18 * 60 + 50 and asof.date() == now.date()
    if live:
        return f"<i>Данные на {asof:%H:%M} МСК: сессия идёт (свечи и стакан Т-Инвестиций без задержки).</i>"
    return f"<i>Биржа сейчас закрыта - показан итог сессии {asof:%d.%m} (по закрытию).</i>"

def _fbook(t: str):
    b = _flow_data.get("books", {}).get(t)
    return b if b and not b.get("empty") else None

def aggregate_book(items: list) -> dict | None:
    xs = [b["bid_share"] for b in items if b]
    return {"bid_share": sum(xs) / len(xs), "n": len(xs)} if xs else None

def index_book():
    return aggregate_book([_fbook(t) for t in _flow_data.get("books", {})])

def sector_book(sector: str):
    return aggregate_book([_fbook(t) for t in _sector_members(sector)])

def _c_book(b: dict | None) -> str:
    return "  - " if not b else f"{b['bid_share']:>3.0f}%"

def _no_pos_banner() -> str:
    return ("⚠️ Позиции физ./юр. лиц (фьючерсы) не получены: " + esc(_flow_reason()) +
            ". Внутридневные - только по подписке AlgoPack, бесплатно биржа публикует итоги дня. "
            "Показано давление покупателей/продавцов по свечам и стакану Т-Инвестиций (без задержки). Диагностика: /flowcheck")

def render_main(mode: str, tf: str) -> tuple[str, "InlineKeyboardMarkup"]:
    name = FLOW_TFS[tf][0]
    have_pos = _have_pos()
    pos_view = (mode == "p" and have_pos)
    if pos_view:
        title = "📈 <b>Лонги и шорты: физ. и юр. лица</b>"
    elif mode == "p":
        title = "📈 <b>Лонги и шорты: кто давит на рынке</b>"
    else:
        title = "💹 <b>Покупки и продажи в акциях</b>"
    lines = []
    if pos_view:
        lines.append(f"{'':<11}{'ФИЗ':>5}{'ЮР':>5}{'бум':>4}")
    else:
        lines.append(f"{'':<11}{'Пок%':>4}{'Ст%':>5}{'ΔЦ%':>6}" + (f"{'ФИЗ':>4}{'ЮР':>3}" if have_pos else ""))
    code, iname, ip = _index_pos(tf)
    ipr = index_pressure(tf)
    if pos_view:
        lines.append(f"{'ИНДЕКС':<11}{_c_pos(ip['fiz']) if ip and 'fiz' in ip else '  - ':>5}{_c_pos(ip['yur']) if ip and 'yur' in ip else '  - ':>5}{'':>4}")
    else:
        row = f"{'ИНДЕКС':<11}{_c_buy(ipr):>4}{_c_book(index_book()):>5}{_c_chg(ipr):>6}"
        if have_pos:
            fa = _arrow(ip["fiz"]) if ip and "fiz" in ip else "·"
            ya = _arrow(ip["yur"]) if ip and "yur" in ip else "·"
            row += f"{fa:>4}{ya:>3}"
        lines.append(row)
    sectors_btn = []
    for idx, sec in enumerate(_allowed_sectors()):
        if not _sector_members(sec):
            continue
        sp, spr = sector_positions(sec, tf), sector_pressure(sec, tf)
        if pos_view:
            lines.append(f"{sec[:10]:<11}{_c_pos(sp['fiz']):>5}{_c_pos(sp['yur']):>5}{sp['n']:>4}")
        else:
            row = f"{sec[:10]:<11}{_c_buy(spr):>4}{_c_book(sector_book(sec)):>5}{_c_chg(spr):>6}"
            if have_pos:
                fa = sp["fiz"]["arrow"] if sp["fiz"] else "·"
                ya = sp["yur"]["arrow"] if sp["yur"] else "·"
                row += f"{fa:>4}{ya:>3}"
            lines.append(row)
        sectors_btn.append((sec, f"s{idx}"))
    cov = _flow_data["cov"]
    notes = [f"Таймфрейм: <b>{name}</b>. Бумаг со свечами: {cov.get('candles', 0)}/{cov.get('universe', 0)}, "
             f"стаканов: {cov.get('books', 0)}, фьючерсов с позициями: {cov.get('pos_ok', 0)}/{cov.get('pos_total', 0)}."]
    mn = _market_note()
    if mn:
        notes.append(mn)
    if not have_pos:
        notes.append(_no_pos_banner())
    else:
        _first = next((v for v in _flow_data["pos"].values() if v and "rows" in v), None)
        _asof = (ip or {}).get("asof") if ip else None
        if _asof is None and _first:
            _pt = positions_tf(_first["rows"], 1440)
            _asof = _pt["asof"] if _pt else None
        _src = str((_first or {}).get("src", ""))
        _kind = "внутридневные" if cov.get("intraday") else "дневные, по закрытию"
        _note = f"<i>Позиции: {esc(_src)}, {_kind}" + (f", на {_asof:%d.%m}" if _asof else "") + "."
        _today = datetime.now(timezone(timedelta(hours=3))).date()
        if _asof is not None and not cov.get("intraday") and _asof.date() < _today and _today.weekday() < 5:
            _note += " Итог за сегодня биржа публикует после вечернего клиринга."
        notes.append(_note + "</i>")
        if tf != "1d" and not cov.get("intraday"):
            notes.append("<i>Данные по ФИЗ/ЮР дневные: стрелки на 1ч/4ч показывают изменение за день.</i>")
    text = "\n".join([title, "", _pre(lines), _legend(mode, tf), *notes, "", "Выберите сектор или откройте индекс:"])
    kb = _flow_keyboard(mode, tf, "m", [("📊 Индекс", "i")] + sectors_btn + [("📝 Сводка", "r")])
    return text[:3950], kb

def _pos_lines(label: str, p: dict | None, tf: str) -> list[str]:
    """Блок текста про позиции ФИЗ/ЮР одной бумаги или индекса: кто лонгует, кто шортит, что менялось."""
    if not p:
        return [f"• {label}: позиции физ/юр сейчас недоступны"]
    out = [f"<b>{esc(label)}</b>"]
    per = "день (данные дневные)" if p.get("fallback_1d") else FLOW_TFS[tf][0]
    for grp, gname in (("fiz", "Физ. лица"), ("yur", "Юр. лица")):
        g = p.get(grp)
        if not g:
            continue
        side = "в лонге" if g["net"] > 0 else "в шорте"
        out.append(f"• {gname}: {_bias(g)}, нетто {g['net']:+,.0f} ({side})".replace(",", " ")
                   + (f", по участникам {g['long_num_share']:.0f}% в лонге" if g.get("long_num_share") is not None else ""))
        out.append(f"   за {per}: {esc(_who_does(g))}" + (f" ({g['d_share']:+.1f} п.п. лонга)" if g.get("d_share") is not None else ""))
    return out

def _book_lines(b: dict | None, empty_hint: str = "") -> list[str]:
    if b is None:
        return []
    if b.get("empty"):
        return ["• стакан пуст: биржа закрыта или заявок нет" + empty_hint]
    side = "покупателей" if b["bid_share"] >= 50 else "продавцов"
    share = b["bid_share"] if b["bid_share"] >= 50 else 100 - b["bid_share"]
    out = [f"• стакан сейчас ({b['levels']} ур.): заявок на покупку {b['bid_share']:.0f}% / на продажу {100 - b['bid_share']:.0f}% "
           f"- перевес {side} {share:.0f}%" + (f", в 5 лучших уровнях {b['bid_share5']:.0f}% покупки" if b.get("bid_share5") is not None else "")]
    if b.get("spread_pct") is not None:
        _n = lambda x: f"{x:,.0f}".replace(",", " ")
        out.append(f"   спред {b['spread_pct']:.3f}%; крупнейшая заявка на покупку {_n(b['wall_bid'][1])} лот. "
                   f"({b['wall_bid'][2]:.2f}% ниже), на продажу {_n(b['wall_ask'][1])} лот. ({b['wall_ask'][2]:.2f}% выше)")
    return out

def _no_fut_reason(ticker: str) -> str:
    """Почему нет разбивки физ/юр по бумаге - конкретно, а не «нет или не отдала»."""
    listing = _forts_assets_cache.get("assets") or set()
    codes = _stock_fut_codes(ticker)
    if not listing:
        return "Список фьючерсов биржи не получен, поэтому разбивку физ/юр показать не могу (диагностика: /flowcheck)."
    found = _fut_match(ticker)
    if not found:
        return (f"В списке биржи нет фьючерса с кодами {', '.join(codes[:3])} - разбивки физ/юр нет. "
                f"Если фьючерс на бумагу существует, пришлите его код - добавлю.")
    perr = (_flow_data["pos"].get(ticker) or {}).get("error")
    if ticker not in _flow_data["pos"]:
        return f"Фьючерс {found} найден, но позиции по нему в этот раз не запрашивались (обновите через 10 минут)."
    return f"Фьючерс {found} найден, но биржа не отдала по нему данные: {esc(str(perr or 'нет строк')[:120])}."

def _verdict(signals: list) -> str:
    """Итог по независимым признакам. Пороги 55/45 условные: это описание перекоса, а не прогноз."""
    votes = [(lab, 1 if sh >= 55 else (-1 if sh <= 45 else 0)) for lab, sh in signals if sh is not None]
    if len(votes) < 2:
        return ""
    s = sum(v for _, v in votes)
    if s > 0:
        who = ", ".join(l for l, v in votes if v > 0)
        return f"🟢 Условный перевес покупателей: {sum(1 for _, v in votes if v > 0)} из {len(votes)} признаков ({who})"
    if s < 0:
        who = ", ".join(l for l, v in votes if v < 0)
        return f"🔴 Условный перевес продавцов: {sum(1 for _, v in votes if v < 0)} из {len(votes)} признаков ({who})"
    return "⚪ Явного перевеса нет: признаки расходятся или близки к 50/50"

def render_index(mode: str, tf: str) -> tuple[str, "InlineKeyboardMarkup"]:
    name = FLOW_TFS[tf][0]
    L = [f"📊 <b>Индекс МосБиржи · {name}</b>", ""]
    any_pos = False
    for code, iname, _ in FLOW_INDEX_FUT:
        p = _fpos(code, tf)
        any_pos = any_pos or bool(p)
        if p:
            L += _pos_lines(f"Фьючерс {iname} ({code})", p, tf) + [""]
    pr = index_pressure(tf)
    sig = []
    if pr:
        L.append("<b>Акции индекса (оценка по свечам, без разбивки на физ/юр)</b>")
        L.append(f"• покупки {pr['buy_pct']:.0f}% / продажи {100 - pr['buy_pct']:.0f}%, оборот {_money(pr['val'])}, "
                 f"средний ход {pr['chg']:+.2f}% ({pr['n']} бумаг)")
        sig.append(("свечи", pr["buy_pct"]))
        ranked = sorted(((t, _fpress(t, tf)) for t in _flow_data["candles"]), key=lambda x: (x[1] or {"buy_pct": 50})["buy_pct"])
        ranked = [(t, p) for t, p in ranked if p and p["val"] > 0]
        if len(ranked) >= 6:
            L.append("• сильнее покупают: " + ", ".join(f"{t} {p['buy_pct']:.0f}%" for t, p in reversed(ranked[-5:])))
            L.append("• сильнее продают: " + ", ".join(f"{t} {p['buy_pct']:.0f}%" for t, p in ranked[:5]))
    ib = index_book()
    if ib:
        L.append(f"• стакан ликвидных бумаг ({ib['n']} шт., снимок сейчас): заявок на покупку {ib['bid_share']:.0f}% / на продажу {100 - ib['bid_share']:.0f}%")
        sig.append(("стакан", ib["bid_share"]))
    v = _verdict(sig)
    if v:
        L += ["", v]
    if not any_pos:
        L += ["", "<i>Официальные позиции по фьючерсам на индекс сейчас недоступны (" + esc(_flow_reason()) + "). Источники: /flowcheck</i>"]
    mn = _market_note()
    if mn:
        L += ["", mn]
    kb = _flow_keyboard(mode, tf, "i", back=[("⬅ К секторам", "m")])
    return "\n".join(L)[:3950], kb

def render_sector(mode: str, tf: str, idx: int) -> tuple[str, "InlineKeyboardMarkup"]:
    secs = _allowed_sectors()
    sector = secs[idx] if 0 <= idx < len(secs) else ""
    members = _sector_members(sector)
    name = FLOW_TFS[tf][0]
    have_pos = _have_pos()
    pos_view = (mode == "p" and have_pos)
    sp, spr = sector_positions(sector, tf), sector_pressure(sector, tf)
    L = [f"🏭 <b>{esc(sector)} · {name}</b>", ""]
    for grp, gname in (("fiz", "Физ. лица"), ("yur", "Юр. лица")):
        g = sp.get(grp)
        if g:
            L.append(f"• {gname}: в среднем лонг {g['long_share']:.0f}% / шорт {100 - g['long_share']:.0f}%, "
                     f"нетто-лонг в {g['n_net_long']} из {g['n']} бумаг, за {name}: {g['arrow']}")
    if spr:
        L.append(f"• акции сектора: покупки {spr['buy_pct']:.0f}% / продажи {100 - spr['buy_pct']:.0f}% (оценка по свечам), оборот {_money(spr['val'])}")
    sb = sector_book(sector)
    if sb:
        L.append(f"• стакан ({sb['n']} бумаг, снимок сейчас): заявок на покупку {sb['bid_share']:.0f}% / на продажу {100 - sb['bid_share']:.0f}%")
    rows = []
    if pos_view:
        rows.append(f"{'':<7}{'ФИЗ':>5}{'ЮР':>5}{'Пок%':>5}")
        key = lambda t: -((_fpos(t, tf) or {}).get("fiz", {}) or {}).get("long_share", -1) if _fpos(t, tf) else 1
    else:
        rows.append(f"{'':<7}{'Пок%':>4}{'Ст%':>5}{'ΔЦ%':>6}" + (f"{'ФИЗ':>4}{'ЮР':>3}" if have_pos else ""))
        key = lambda t: -(_fpress(t, tf) or {"buy_pct": -1})["buy_pct"]
    for t in sorted(members, key=key):
        p, pr = _fpos(t, tf), _fpress(t, tf)
        if pos_view:
            rows.append(f"{t:<7}{_c_pos(p['fiz']) if p and 'fiz' in p else '  - ':>5}{_c_pos(p['yur']) if p and 'yur' in p else '  - ':>5}{_c_buy(pr):>5}")
        else:
            row = f"{t:<7}{_c_buy(pr):>4}{_c_book(_fbook(t)):>5}{_c_chg(pr):>6}"
            if have_pos:
                fa = _arrow(p["fiz"]) if p and "fiz" in p else "·"
                ya = _arrow(p["yur"]) if p and "yur" in p else "·"
                row += f"{fa:>4}{ya:>3}"
            rows.append(row)
    L += ["", _pre(rows), _legend(mode, tf), "Выберите акцию:"]
    kb = _flow_keyboard(mode, tf, f"s{idx}", [(t, f"t{t}") for t in sorted(members)], back=[("⬅ К секторам", "m")])
    return "\n".join(L)[:3950], kb

async def render_stock(mode: str, tf: str, ticker: str) -> tuple[str, "InlineKeyboardMarkup"]:
    info = MOEX_STOCKS.get(ticker)
    if not info:
        return "Бумага не найдена.", _flow_keyboard(mode, tf, "m", back=[("⬅ К секторам", "m")])
    sector = info[2]
    secs = _allowed_sectors()
    sidx = secs.index(sector) if sector in secs else 0
    name = FLOW_TFS[tf][0]
    L = [f"📌 <b>{esc(ticker)}</b> · {esc(info[1])} · {esc(sector)} · {name}", ""]
    signals = []
    p = _fpos(ticker, tf)
    if p:
        L += _pos_lines(f"Фьючерс на {ticker}", p, tf)
        L.append("")
    pr = _fpress(ticker, tf)
    L.append("<b>Кто давит: покупатели или продавцы</b> (по акции биржа не раскрывает физ/юр - это оценка по рынку)")
    if pr:
        L.append(f"• свечи за {name}: покупки {pr['buy_pct']:.0f}% / продажи {100 - pr['buy_pct']:.0f}%, "
                 f"оборот {_money(pr['val'])}, цена {pr['chg']:+.2f}%")
        signals.append(("свечи", pr["buy_pct"]))
    else:
        L.append("• свечей по бумаге нет")
    tr = await fetch_trade_flow(info[0])
    if tr and tr["n"] and tr["buy_pct"] is not None:
        L.append(f"• реальные сделки за последний час (по направлению сделки): покупки {tr['buy_pct']:.0f}% / "
                 f"продажи {100 - tr['buy_pct']:.0f}% ({tr['n']} сделок, {_money(tr['buy_val'] + tr['sell_val'])})")
        signals.append(("сделки", tr["buy_pct"]))
    elif tr is not None:
        L.append("• сделок за последний час не было (биржа закрыта или бумага не торговалась)")
    bk = await fetch_orderbook_stats(info[0])
    L += _book_lines(bk)
    if bk and not bk.get("empty"):
        signals.append(("стакан", bk["bid_share"]))
    v = _verdict(signals)
    if v:
        L += ["", v]
    if pr and pr.get("asof") is not None:
        note = _session_note(pr["asof"])
        if note:
            L += ["", note]
    if not p:
        L += ["", "<i>" + _no_fut_reason(ticker) + "</i>"]
    kb = _flow_keyboard(mode, tf, f"t{ticker}", back=[(f"⬅ {sector[:12]}", f"s{sidx}"), ("К секторам", "m")])
    return "\n".join(L)[:3950], kb

async def render_flow(mode: str, tf: str, view: str):
    if view == "m":
        return render_main(mode, tf)
    if view == "i":
        return render_index(mode, tf)
    if view == "r":
        text = await build_sentiment_report()
        return text, _flow_keyboard(mode, tf, "r", back=[("⬅ К таблице", "m")])
    if view.startswith("s") and view[1:].isdigit():
        return render_sector(mode, tf, int(view[1:]))
    if view.startswith("t"):
        return await render_stock(mode, tf, view[1:])
    return render_main(mode, tf)

async def _flow_open(update: Update, mode: str):
    status = await update.message.reply_text("⏳ Собираю свечи по акциям и позиции по фьючерсам... при первом открытии до 2-3 минут")
    try:
        await asyncio.wait_for(ensure_flow_data(), timeout=175)
        text, kb = await render_flow(mode, "1d", "m")
        await status.edit_text(text, parse_mode="HTML", reply_markup=kb, **_no_preview())
    except asyncio.TimeoutError:
        await status.edit_text("⏱ Слишком долго собираются данные (очередь запросов к бирже), попробуйте ещё раз.")
    except Exception as e:
        logger.warning(f"_flow_open: {e}")
        await status.edit_text(f"⚠️ Ошибка: {esc(str(e))[:200]}")

async def cmd_sentiment(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/sentiment (/longshort) - лонги и шорты физ. и юр. лиц: таблица индекс -> сектора -> акции, таймфреймы 1ч/4ч/1д."""
    await _flow_open(update, "p")

async def cmd_flow(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/flow (/buysell) - покупки и продажи в акциях: таблица индекс -> сектора -> акции, таймфреймы 1ч/4ч/1д."""
    await _flow_open(update, "f")

async def flow_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    try:
        _, mode, tf, view = q.data.split(":", 3)
        if mode not in ("p", "f") or tf not in FLOW_TFS:
            raise ValueError
    except ValueError:
        await q.answer()
        return
    try:
        stale = not _flow_data["candles"] or time.time() - _flow_data["ts"] >= FLOW_TTL
        await q.answer("Обновляю данные, это займёт до пары минут..." if stale else None)
        if stale:
            await asyncio.wait_for(ensure_flow_data(), timeout=175)
        text, kb = await render_flow(mode, tf, view)
        await q.edit_message_text(text, parse_mode="HTML", reply_markup=kb, **_no_preview())
    except Exception as e:
        if "not modified" in str(e).lower():
            return
        logger.warning(f"flow_callback {q.data}: {e}")


async def probe_flow_sources() -> list[str]:
    """Живая проверка всех источников, на которых стоит /flow и /longshort: что работает, что нет и почему."""
    L = ["🔎 Проверка источников /flow", ""]
    try:
        ok, err, _c = await asyncio.to_thread(_TLS.handshake, "iss.moex.com", 443, 8.0)
        L.append(("✅" if ok else "❌") + " TLS iss.moex.com" + ("" if ok else f": {err[:80]} ({_TLS.hint(err)})"))
    except Exception:
        pass
    figi = (MOEX_STOCKS.get("SBER") or ("",))[0]
    try:
        df = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_HOUR", 10)
        n = 0 if df is None else len(df)
        last = ""
        if n:
            last = f", последняя {pd.to_datetime(df['timestamp'], utc=True).iloc[-1].tz_convert('Europe/Moscow'):%d.%m %H:%M}"
        L.append(f"{'✅' if n else '❌'} T-Invest свечи SBER: {n} шт.{last}")
    except Exception as e:
        L.append(f"❌ T-Invest свечи: {str(e)[:80]}")
    tr = await fetch_trade_flow(figi)
    L.append(("✅" if tr is not None else "❌") + " T-Invest сделки SBER" + (
        (f": {tr['n']} за час" + (" (биржа закрыта или сделок не было)" if not tr['n'] else "")) if tr is not None
        else f": {_trade_err.get('last', 'нет ответа')}"))
    bk = await fetch_orderbook_stats(figi)
    L.append(("✅" if bk is not None else "❌") + " T-Invest стакан SBER" + ("" if bk is None else (": пуст (биржа закрыта?)" if bk.get("empty") else f": {bk['levels']} уровней, покупка {bk['bid_share']:.0f}%")))
    L.append("")
    L.append(f"Токен AlgoPack (платные внутридневные позиции): {'задан' if MOEX_ALGOPACK_TOKEN else 'не задан'}")
    for code, name, assets in FLOW_INDEX_FUT[:1] + [("SBER", "Сбербанк", _stock_fut_assets("SBER"))]:
        _forts_cache.pop(code, None)
        r = await fetch_forts_positions(code, assets)
        good = "rows" in r
        L.append(f"{'✅' if good else '❌'} позиции физ/юр, {name}: " + (f"{r.get('src')}, на {r.get('asof')}" if good else "нет"))
        for d in _forts_diag.get(code, [])[:6]:
            L.append("    · " + d[:130])
    try:
        listing = await _forts_asset_listing()
        unmatched = [t for t in FLOW_STOCK_FUTURES if t in MOEX_STOCKS and not _fut_match(t)]
        L.append("")
        L.append(f"Фьючерсов в списке биржи: {len(listing)}. Акции из списка бота без найденного фьючерса: "
                 + (", ".join(f"{t} (искал {'/'.join(_stock_fut_codes(t)[:3])})" for t in unmatched) if unmatched else "нет, все сопоставлены"))
        short = sorted(x.upper() for x in listing if x.isalpha() and 3 <= len(x) <= 5)
        if unmatched and short:
            L.append("Коды у биржи: " + ", ".join(short[:90]))
    except Exception:
        pass
    L += ["", "Если позиции ❌, а T-Invest ✅ - /longshort и /flow всё равно работают: показывают давление по свечам, "
              "сделкам и стакану. Пришлите этот ответ, если нужно подобрать источник позиций."]
    return L

@admin_only
async def cmd_flowcheck(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/flowcheck - проверка всех источников /flow и /longshort."""
    status = await update.message.reply_text("🔎 Проверяю источники...")
    try:
        lines = await asyncio.wait_for(probe_flow_sources(), timeout=150)
        await status.edit_text("\n".join(lines)[:3900])
    except Exception as e:
        await status.edit_text(f"⚠️ Проверка не завершилась: {str(e)[:200]}")

_last_weekend_topic_ts: dict[str, float] = {}
WEEKEND_TOPIC_COOLDOWN_SEC = 3600  # один и тот же повод (сектор/новость/компания) - не чаще раза в час

async def run_weekend_briefing(app):
    """
    По выходным MOEX торгует только в рамках доп.сессии выходного дня
    (низкая ликвидность, цена почти не двигается), но новости, гео-события
    и товарные рынки продолжают жить своей жизнью - а в понедельник на
    основной сессии всё это может резко ударить по открытию.

    run_geopolitical_scan уже работает 24/7 (без привязки к торговому дню)
    и обновляет секторальные модификаторы по свежим commodity/macro/
    секторным новостям - поэтому здесь не нужно заново лезть в RSS, только
    собрать то, что уже накопилось в Redis, в читаемый брифинг.

    ЭТО НЕ СИГНАЛ. Без SL/TP, без кнопки "войти" - чистая рекомендация
    "на что обратить внимание перед открытием понедельника", решение о
    входе (в том числе на доп.сессии выходного дня, если бумага туда
    допущена) остаётся полностью за пользователем.
    """
    global _last_weekend_topic_ts
    if not get_weekend_briefing_enabled():  # выключен кнопкой/командой /weekend - ничего не собираем и не зовём ИИ
        return
    weekday, hour, _ = get_msk_time()
    if weekday not in (5, 6):  # только суббота/воскресенье
        return
    if not (9 <= hour < 22):  # раньше слал и в 2-3 ночи, разумных часов не было вообще
        return

    mods = _load_sector_modifiers()
    strong_mods = {s: m for s, m in mods.items() if abs(m.get("strength", 0)) >= 6}

    try:
        macro_news = [it for it in await fetch_macro_news() if it.get("age_min", 999) <= 360]
    except Exception as e:
        logger.debug(f"run_weekend_briefing macro: {e}")
        macro_news = []

    # 🟢 Раньше по выходным сканировался только сектор/макро/сырьё
    # (run_geopolitical_scan работает 24/7), а конкретные компании из
    # вотчлиста - никогда: run_news_driven_scan, который следит именно за
    # новостями по тикерам (дивиденды/отчёты/допэмиссия), жёстко завязан на
    # is_trading_day и по выходным не запускается вообще. А именно на
    # выходных компании чаще всего и объявляют такое - когда рынок закрыт
    # и не может сразу отреагировать. Добавляем отдельный лёгкий обход
    # вотчлиста здесь, независимо от торгового дня.
    company_facts: list[tuple[str, dict]] = []
    try:
        wl = load_watchlist()
    except Exception:
        wl = []
    if wl:
        async def _fetch_company_news(t: str):
            try:
                sector_t = MOEX_STOCKS.get(t, ("", "", ""))[2]
                items = await fetch_russian_news(t, sector_t)  # уже сохраняет sustained facts как побочный эффект
                strong = [it for it in items
                          if it.get("is_fact") and it.get("is_specific") and not it.get("is_opinion")
                          and abs(it.get("weight", 0)) >= 6 and it.get("age_min", 999) <= 360]
                return t, strong
            except Exception as e:
                logger.debug(f"run_weekend_briefing company news {t}: {e}")
                return t, []

        try:
            results = await asyncio.wait_for(
                asyncio.gather(*[_fetch_company_news(t) for t in wl], return_exceptions=True),
                timeout=60.0
            )
            for res in results:
                if isinstance(res, Exception):
                    continue
                t, strong = res
                for it in strong:
                    company_facts.append((t, it))
        except asyncio.TimeoutError:
            logger.warning("run_weekend_briefing: таймаут скана компаний (60с)")

    # 🌍 Главное в мире и РФ за 48 ч (раньше - максимум 3 заголовка по узким фразам-ключам)
    digest_events: list[dict] = []
    try:
        _dg = await build_news_digest(window_min=2880, top_n=24)
        digest_events = [e for e in await ai_digest_events(_dg, background=True)
                         if e["confidence"] >= 65 and e["importance"] >= 6][:6]
    except Exception as e:
        logger.debug(f"run_weekend_briefing digest: {e}")

    if not strong_mods and not macro_news and not company_facts and not digest_events:
        return

    # 🟢 Раньше ключ дедупа включал текст m['reason'] - а он от AI-классификатора
    # (см. classify_geopolitical_impact), который мог формулировать чуть
    # иначе один и тот же повод при каждой переклассификации (см. фикс
    # _already_classified выше) - из-за этого дедуп почти никогда не
    # срабатывал, и весь брифинг слался заново каждый час с той же сутью,
    # но другими словами. Теперь ключ - только сектор/заголовок/компания,
    # без изменчивого текста причины, плюс cooldown по каждой теме отдельно
    # (не по всему сообщению целиком).
    now = time.time()
    topic_keys = {f"sector_{s}" for s in strong_mods}
    topic_keys |= {f"macro_{it['title'][:60]}" for it in macro_news}
    topic_keys |= {f"company_{t}_{it.get('event', it['title'][:40])}" for t, it in company_facts}
    topic_keys |= {f"event_{e['headline_ru'][:60]}" for e in digest_events}

    new_topics = {k for k in topic_keys if now - _last_weekend_topic_ts.get(k, 0) >= WEEKEND_TOPIC_COOLDOWN_SEC}
    if not new_topics:
        return
    for k in topic_keys:
        _last_weekend_topic_ts[k] = now
    if len(_last_weekend_topic_ts) > 300:
        trimmed = sorted(_last_weekend_topic_ts.items(), key=lambda x: -x[1])[:150]
        _last_weekend_topic_ts = dict(trimmed)

    lines = [
        "📅 <b>ВЫХОДНОЙ БРИФИНГ - не сигнал, к размышлению</b>",
        "<i>Рынок почти не движется, но новостной фон копится к понедельнику</i>",
        "",
    ]

    if company_facts:
        lines.append("🏢 <b>Новости по компаниям из вотчлиста:</b>")
        for t, it in sorted(company_facts, key=lambda x: -abs(x[1].get("weight", 0)))[:8]:
            name = MOEX_STOCKS.get(t, ("", t, ""))[1]
            lines.append(f"   • <b>{esc(t)}</b> ({esc(name)}): {esc(news_display_text(it, 130))} ({it.get('weight', 0):+d}/10)")
        lines.append("")

    if digest_events:
        lines.append("🌐 <b>Главное в мире и России:</b>")
        for e in digest_events:
            imps = ", ".join(f"{'📈' if i['direction'] == 'bullish' else '📉'}{i['sector']}" for i in e["impacts"][:4])
            lines.append(f"   • [{e['region']}] {esc(e['headline_ru'])}" + (f" - {esc(imps)}" if imps else ""))
        lines.append("")

    if strong_mods:
        lines.append("🌍 <b>Активный секторальный фон:</b>")
        for sector, mod in sorted(strong_mods.items(), key=lambda x: -abs(x[1].get("strength", 0))):
            direction = mod.get("direction", "")
            arrow = ("🟢 ПОЗИТИВ" if direction == "bullish" else
                     "🔴 НЕГАТИВ" if direction == "bearish" else "⚪")
            tickers_in_sector = [tk for tk, v in MOEX_STOCKS.items() if v[2] == sector][:4]
            _sgn = "+" if direction == "bullish" else "-" if direction == "bearish" else ""
            lines.append(f"{arrow} <b>{esc(sector)}</b> (сила {_sgn}{mod.get('strength', 0)}/10)")
            lines.append(f"   <i>{esc(str(mod.get('reason', ''))[:150])}</i>")
            if tickers_in_sector:
                lines.append(f"   Бумаги сектора: {', '.join(esc(t) for t in tickers_in_sector)}")
        lines.append("")

    if macro_news:
        lines.append("📰 <b>Свежий общий макрофон:</b>")
        for it in macro_news[:4]:
            lines.append(f"   • {esc(news_display_text(it, 140))} <i>({it.get('age_min', 0):.0f} мин назад)</i>")
        lines.append("")

    lines.append(
        "⚠️ Это ИНФОРМАЦИЯ, а не торговый сигнал. На доп.сессии выходного дня "
        "торгуется ограниченный список бумаг, ликвидность низкая, спреды широкие - "
        "решение и риск полностью на тебе."
    )

    text = "\n".join(lines)
    for chat_id in SCANNER_CHAT_IDS:
        try:
            await app.bot.send_message(chat_id, text, parse_mode="HTML")
        except Exception as e:
            logger.warning(f"Weekend briefing failed for {chat_id}: {e}")

async def run_weekend_briefing_loop(app):
    while True:
        try:
            if get_weekend_briefing_enabled():
                await run_weekend_briefing(app)
        except Exception as e:
            logger.warning(f"run_weekend_briefing_loop: {e}")
        await asyncio.sleep(3600)  # раз в час - геомодификаторы обновляются раз в 30 мин, чаще не нужно

_classified_headlines_ts: dict[str, float] = {}
CLASSIFIED_HEADLINE_TTL_SEC = 3600  # не переклассифицировать тот же заголовок чаще раза в час

AI_BG_MAX_PER_HOUR = int(os.getenv("AI_BG_MAX_PER_HOUR", "10"))   # фоновых вызовов ИИ в час
_bg_ai_calls: list[float] = []

def _bg_ai_allow() -> bool:
    """Скользящий бюджет ФОНОВЫХ вызовов ИИ (гео-скан, брифинг). Сигналы и команды (/digest,
    /whysector) под него не попадают. Иначе фон за пару часов выжигает бесплатные квоты, и ИИ
    пропадает именно тогда, когда нужен для сигнала."""
    now = time.time()
    while _bg_ai_calls and now - _bg_ai_calls[0] > 3600:
        _bg_ai_calls.pop(0)
    if len(_bg_ai_calls) >= AI_BG_MAX_PER_HOUR:
        return False
    _bg_ai_calls.append(now)
    return True

def _already_classified(title: str) -> bool:
    """
    Раньше один и тот же заголовок (пока age_min<=60) переклассифицировался
    заново каждые 30 минут - LLM не полностью детерминирован, поэтому
    "reason" для того же события каждый раз выходил с чуть другой
    формулировкой, и _set_sector_modifier перезаписывал модификатор новым
    текстом. Это ломало дедуп в выходном брифинге (он был завязан на текст
    reason) и просто жгло квоту ИИ на переклассификацию того, что уже
    классифицировано. Теперь один заголовок классифицируется не чаще раза
    в час, независимо от того, сколько раз цикл его увидит за это время.
    """
    now = time.time()
    key = re.sub(r'[^\w\s]', '', title.lower()).strip()[:80]
    last = _classified_headlines_ts.get(key, 0)
    if now - last < CLASSIFIED_HEADLINE_TTL_SEC:
        return True
    if not _bg_ai_allow():
        return True    # бюджет часа выбран: пропускаем БЕЗ пометки - заголовок вернётся в следующем цикле
    _classified_headlines_ts[key] = now
    if len(_classified_headlines_ts) > 500:
        cutoff = now - CLASSIFIED_HEADLINE_TTL_SEC * 2
        for k in [k for k, v in _classified_headlines_ts.items() if v < cutoff]:
            del _classified_headlines_ts[k]
    return False

async def run_geopolitical_scan():
    """
    Фоновый цикл - раз в 30 минут проверяет свежие commodity/macro/секторные
    новости по ВСЕМ секторам и прогоняет значимые через AI-классификатор,
    обновляя секторальные модификаторы. Не привязан к конкретному тикеру -
    сканирует сектора целиком, независимо от того, какие тикеры сейчас
    анализируются.

    Три источника новостей, каждый под свою группу секторов:
    - fetch_commodity_news: нефтегаз, металлы, горнодобыча, золото, уголь,
      химия - через англоязычные commodity-издания (OilPrice, Mining.com).
    - fetch_sector_news: банки, финансы, IT, телеком, ритейл, e-commerce,
      медицина, транспорт, девелопмент - через русскоязычные источники
      (Interfax, TASS, Kommersant), так как эти сектора зависят от
      регуляторики ЦБ, санкций, потребительского рынка, а не мировых
      сырьевых цен.
    - fetch_macro_news: общерыночные факторы (ставка ЦБ, курс рубля,
      общие санкции) - могут задеть любой сектор, AI сам определяет какой.
    """
    while True:
        try:
            if not get_ai_enabled():
                await asyncio.sleep(1800)
                continue
            for sector in COMMODITY_SECTORS:
                try:
                    news = await fetch_commodity_news(sector)
                except Exception as e:
                    logger.debug(f"run_geopolitical_scan fetch {sector}: {e}")
                    continue

                for item in news[:2]:  
                    if item.get("age_min", 999) > 60:  
                        continue
                    if _already_classified(item["title"]):
                        continue
                    try:
                        classification = await classify_geopolitical_impact(item["title"])
                    except Exception as e:
                        logger.debug(f"classify_geopolitical_impact: {e}")
                        continue
                    if not classification:
                        continue
                    _apply_classification(classification)

            for sector in SECTOR_NEWS_SECTORS:
                try:
                    news = await fetch_sector_news(sector)
                except Exception as e:
                    logger.debug(f"run_geopolitical_scan fetch_sector_news {sector}: {e}")
                    continue

                for item in news[:2]:
                    if item.get("age_min", 999) > 60:
                        continue
                    if _already_classified(item["title"]):
                        continue
                    try:
                        classification = await classify_geopolitical_impact(item["title"])
                    except Exception as e:
                        logger.debug(f"classify_geopolitical_impact: {e}")
                        continue
                    if not classification:
                        continue
                    _apply_classification(classification)

            try:
                macro_news = await fetch_macro_news()
                for item in macro_news[:2]:
                    if item.get("age_min", 999) > 60:
                        continue
                    if _already_classified(item["title"]):
                        continue
                    classification = await classify_geopolitical_impact(item["title"])
                    if not classification:
                        continue
                    _apply_classification(classification)
            except Exception as e:
                logger.debug(f"run_geopolitical_scan macro: {e}")

            # 🌍 Дайджест мира и РФ: все ленты без стоп-слов, ИИ даёт направление по каждому
            # сектору отдельно и обязан ссылаться на заголовки (см. build_news_digest).
            try:
                _dg = await build_news_digest()
                _events = await ai_digest_events(_dg, background=True)
                _n = apply_digest_events_to_modifiers(_events)
                logger.info(f"Digest: лент {_dg['feeds_ok']}/{_dg['feeds_total']}, важных {_dg['pool']}, "
                            f"событий {len(_events)}, модификаторов обновлено {_n}"
                            + (f", не отвечают: {', '.join(_dg['failed'][:8])}" if _dg.get("failed") else ""))
            except Exception as e:
                logger.warning(f"run_geopolitical_scan digest: {e}")

        except Exception as e:
            logger.warning(f"run_geopolitical_scan error: {e}")

        await asyncio.sleep(1800)  


# === AI Response Cache ===
# Sokrashchaet kolichestvo AI-vyzovov, keshiruya otvety po hashu prompta.
import hashlib as _hashlib
_AI_CACHE: dict[str, tuple[str, float]] = {}  # sha1(prompt) -> (response, timestamp)
_AI_CACHE_TTL = 1800  # 30 minut

def _ai_cache_get(prompt: str) -> str | None:
    """Vozvrashaet keshirovannyy otvet ili None."""
    h = _hashlib.sha1(prompt.encode("utf-8", "ignore")).hexdigest()
    entry = _AI_CACHE.get(h)
    if entry and (time.time() - entry[1]) < _AI_CACHE_TTL:
        return entry[0]
    return None

def _ai_cache_set(prompt: str, response: str):
    """Sohranyaet otvet v kesh."""
    h = _hashlib.sha1(prompt.encode("utf-8", "ignore")).hexdigest()
    _AI_CACHE[h] = (response, time.time())
    # Ochistka staryh zapisey (kazhdyy 50-y set)
    if len(_AI_CACHE) > 500:
        now = time.time()
        expired = [k for k, v in _AI_CACHE.items() if (now - v[1]) > _AI_CACHE_TTL * 2]
        for k in expired:
            del _AI_CACHE[k]


# ============================================================================
# 🤖 ПРОВАЙДЕРЫ ИИ: Gemini -> Groq -> OpenRouter (с памятью о недоступных моделях)
# ============================================================================
# Что сломалось в реальных логах (Railway, 04.10.2026) и как исправлено:
#  * Gemini: 429 RESOURCE_EXHAUSTED - дневная квота бесплатного ключа (20 запросов/модель/сутки)
#    уже выбрана. Раньше каждый вызов тратил запрос впустую и шумел в логе; теперь модель
#    "отдыхает" ровно столько, сколько просит Google (retryDelay), а вызов идёт к запасной
#    модели Gemini (квота считается ПО МОДЕЛЯМ) и дальше к Groq.
#  * Groq: llama-3.3-70b-versatile и llama-3.1-8b-instant сняты с бесплатного тарифа
#    16.08.2026 (404 model_not_found). Теперь openai/gpt-oss-120b, openai/gpt-oss-20b,
#    qwen/qwen3.6-27b + автопоиск доступных моделей через models.list().
#  * OpenRouter: 402 (llama без :free - платная), 404 (mixtral/gemma-2 удалены), 400 (phi-3).
#    Теперь только бесплатные модели (:free) + openrouter/free + автопоиск через /models.
#  * gpt-oss - "думающие" модели: рассуждение считается внутри max_tokens, поэтому для них
#    добавлен запас токенов и reasoning_effort=low.
# Все списки моделей переопределяются переменными окружения (модели у провайдеров часто меняются):
#   GEMINI_MODEL, GEMINI_FALLBACK_MODELS, GROQ_MODELS, OPENROUTER_MODELS (через запятую).

_GEMINI_THINKING_HEADROOM = 3000   # запас токенов, если "мышление" Gemini отключить не удалось
_REASONING_HEADROOM = 800          # запас токенов под рассуждение gpt-oss/qwen3 (Groq, OpenRouter)
_last_ai_provider = ""             # кто ответил в последний раз (для диагностики в /digest)
_gemini_cfg_logged: set = set()

GEMINI_FALLBACK_MODELS = [m.strip() for m in os.getenv("GEMINI_FALLBACK_MODELS", "gemini-2.5-flash-lite").split(",") if m.strip()]
OPENROUTER_MODELS = [m.strip() for m in os.getenv(
    "OPENROUTER_MODELS",
    "openai/gpt-oss-120b:free,openai/gpt-oss-20b:free,meta-llama/llama-3.3-70b-instruct:free,"
    "nvidia/nemotron-3-super-120b-a12b:free,openrouter/free").split(",") if m.strip()]

# --- память о недоступных провайдерах/моделях --------------------------------
_AI_BLOCKED: dict[str, tuple[float, str]] = {}   # ключ -> (до какого времени, причина)

def _ai_block(key: str, seconds: float, reason: str) -> None:
    seconds = max(30.0, min(float(seconds), 86400.0))
    prev = _AI_BLOCKED.get(key)
    _AI_BLOCKED[key] = (time.time() + seconds, reason)
    if not prev or prev[0] <= time.time():   # в лог - только новое отключение, без спама
        logger.warning(f"ИИ: {key} отключён на {seconds / 60:.0f} мин - {reason}")

def _ai_is_blocked(key: str) -> bool:
    entry = _AI_BLOCKED.get(key)
    if not entry:
        return False
    if entry[0] <= time.time():
        _AI_BLOCKED.pop(key, None)
        return False
    return True

def _ai_status_summary() -> str:
    """Кто из провайдеров сейчас не отвечает и почему - по одной короткой строке на провайдера
    (для /digest и /whysector): 'Gemini - суточная квота исчерпана (ещё ~9 ч); Groq - модель недоступна (404)'."""
    now = time.time()
    by_provider: dict[str, tuple[set, float]] = {}
    for key, (until, reason) in _AI_BLOCKED.items():
        if until <= now:
            continue
        prov = key.split(":", 1)[0]
        reasons, left = by_provider.get(prov, (set(), 0.0))
        reasons.add(reason)
        by_provider[prov] = (reasons, max(left, until - now))
    names = {"gemini": "Gemini", "groq": "Groq", "openrouter": "OpenRouter"}
    parts = []
    for prov in ("gemini", "groq", "openrouter"):
        if prov in by_provider:
            reasons, left = by_provider[prov]
            mins = left / 60
            parts.append(f"{names[prov]} - {', '.join(sorted(reasons))} (ещё ~{mins / 60:.0f} ч)" if mins >= 90
                         else f"{names[prov]} - {', '.join(sorted(reasons))} (ещё ~{mins:.0f} мин)")
    return "; ".join(parts)

def _parse_retry_seconds(text: str, default: float) -> float:
    """Время ожидания из текста ошибки: 'retryDelay': '33689s', 'retry in 9h21m29.5s', 'try again in 7m12s'."""
    t = str(text)
    m = re.search(r"retryDelay['\"]?\s*:\s*['\"](\d+(?:\.\d+)?)s", t)
    if m:
        return float(m.group(1))
    m = re.search(r"(?:retry|try again) in (?:(\d+)h)?(?:(\d+)m)?(\d+(?:\.\d+)?)s", t, re.I)
    if m:
        return int(m.group(1) or 0) * 3600 + int(m.group(2) or 0) * 60 + float(m.group(3))
    m = re.search(r"retry[- ]after['\"]?\s*[:=]\s*['\"]?(\d+)", t, re.I)
    if m:
        return float(m.group(1))
    return default

def _classify_ai_error(msg: str) -> tuple[str, float, str]:
    """(тип, секунды отдыха, причина) по тексту ошибки провайдера."""
    low = msg.lower()
    if "429" in low or "resource_exhausted" in low or "rate limit" in low or "rate_limit" in low or "quota" in low:
        per_day = "perday" in low or "per day" in low or "per_day" in low or "free-models-per-day" in low
        secs = _parse_retry_seconds(msg, 21600 if per_day else 90)
        return "quota", secs, "суточная квота исчерпана" if per_day else "лимит запросов"
    if "402" in low or "payment required" in low:
        return "paid", 86400, "нужна оплата (402)"
    if "404" in low or "not_found" in low or "model_not_found" in low or "does not exist" in low or "decommission" in low:
        return "gone", 86400, "модель недоступна (404)"
    if "401" in low or "403" in low or "permission_denied" in low or "invalid api key" in low or "api key not valid" in low:
        return "auth", 3600, "ключ не принят (401/403)"
    return "other", 0, ""

# --- Gemini --------------------------------------------------------------------
def _gemini_models() -> list[str]:
    out: list[str] = []
    for m in [GEMINI_MODEL] + GEMINI_FALLBACK_MODELS:
        if m and m not in out:
            out.append(m)
    return out

def _gemini_config(max_tokens: int, json_mode: bool, model: str | None = None):
    """Конфиг генерации Gemini: (config, мышление_отключено).
    gemini-2.5-flash "думает", и мысли считаются внутри max_output_tokens: при небольшом лимите
    ответ приходил пустым или ОБОРВАННЫМ на полуслове. Мышление отключаем (thinking_budget=0),
    а если SDK не умеет - добавляем запас токенов, чтобы на сам ответ их хватило."""
    if not genai_types:
        return None, False
    model = model or GEMINI_MODEL
    think_cfg = None
    # thinking_budget - только для Gemini 2.5; у Gemini 3+ он устарел и может давать 400 INVALID_ARGUMENT
    # (там мышление задаётся иначе) - для них оставляем запас токенов, а не ThinkingConfig
    if "gemini-2.5" in model and "flash" in model and hasattr(genai_types, "ThinkingConfig"):
        try:
            think_cfg = genai_types.ThinkingConfig(thinking_budget=0)
        except Exception as e:
            if "thinking-init" not in _gemini_cfg_logged:
                _gemini_cfg_logged.add("thinking-init")
                logger.warning(f"Gemini: ThinkingConfig(thinking_budget=0) не поддерживается SDK ({e}) - добавляю запас токенов")

    def build(thinking: bool, json_on: bool):
        kw = {"temperature": 0.05,
              "max_output_tokens": max_tokens if thinking else max_tokens + _GEMINI_THINKING_HEADROOM}
        if thinking:
            kw["thinking_config"] = think_cfg
        if json_on:
            kw["response_mime_type"] = "application/json"
        return genai_types.GenerateContentConfig(**kw)

    attempts = []
    if think_cfg is not None:
        attempts.append((True, json_mode))
        if json_mode:
            attempts.append((True, False))
    attempts.append((False, json_mode))
    if json_mode:
        attempts.append((False, False))
    last_err = None
    for thinking, json_on in attempts:
        try:
            cfg = build(thinking, json_on)
            state = f"{model}: thinking={'off' if thinking else 'on(+запас)'}, json={json_on}"
            if state not in _gemini_cfg_logged:
                _gemini_cfg_logged.add(state)
                logger.info(f"Gemini config: {state}")
            return cfg, thinking
        except Exception as e:
            last_err = e
    logger.warning(f"Gemini: не удалось собрать конфиг ({last_err}) - вызов без конфига")
    return None, False

def _gemini_try(model: str, prompt: str, max_tokens: int, json_mode: bool):
    """Один запрос к одной модели Gemini. Текст или None; ошибки API (429/404...) пробрасываются."""
    global _last_ai_provider
    budget = max_tokens
    for attempt in (1, 2):
        cfg, _ = _gemini_config(budget, json_mode, model)
        response = _gemini_client.models.generate_content(model=model, contents=prompt, config=cfg)
        result = response.text.strip() if response.text else ""
        try:
            finish = str(response.candidates[0].finish_reason)
        except Exception:
            finish = ""
        truncated = "MAX_TOKENS" in finish
        if result and not truncated:
            _ai_cache_set(prompt, result)
            _last_ai_provider = f"gemini:{model}"
            return result
        logger.warning(f"Gemini {model}: {'ответ оборван' if result else 'пустой текст'} "
                       f"(finish_reason={finish}, лимит={budget}), попытка {attempt}")
        if attempt == 1:
            budget = max_tokens * 3 + 500          # повтор с большим лимитом
            continue
        if result:                                  # и со второго раза оборван - отдаём, но НЕ кэшируем
            _last_ai_provider = f"gemini:{model} (оборван)"
            return result
    return None

def _gemini_call(prompt: str, max_tokens: int = 400, json_mode: bool = False) -> str:
    """1. Gemini -> запасная модель Gemini (квота считается по моделям) -> Groq -> OpenRouter.
    max_tokens - потолок самого ответа; json_mode - просим валидный JSON (для разбора дайджеста)."""
    if not get_ai_enabled():
        return ""

    cached = _ai_cache_get(prompt)
    if cached:
        return cached

    if _gemini_client and GEMINI_MODEL:
        for model in _gemini_models():
            key = f"gemini:{model}"
            if _ai_is_blocked(key):
                continue
            try:
                result = _gemini_try(model, prompt, max_tokens, json_mode)
                if result:
                    return result
            except Exception as e:
                kind, secs, why = _classify_ai_error(str(e))
                if kind != "other":
                    _ai_block(key, secs, why)
                else:
                    logger.warning(f"Gemini {model} error: {str(e)[:200]}")

    return _groq_call(prompt, max_tokens, json_mode)

# --- Groq ----------------------------------------------------------------------
_GROQ_NOT_CHAT = re.compile(r"whisper|tts|orpheus|guard|safeguard|embed|compound|distil|vision-preview", re.I)
_groq_discovered: dict = {"ts": 0.0, "models": []}

def _groq_discover_models() -> list[str]:
    """Модели, которые Groq отдаёт по ключу сейчас (кэш 6 ч). Нужны, когда сконфигурированные сняты."""
    now = time.time()
    if now - _groq_discovered["ts"] < 21600:
        return _groq_discovered["models"]
    ids: list[str] = []
    try:
        data = groq_client.models.list()
        for m in (getattr(data, "data", None) or data):
            mid = getattr(m, "id", None) or (m.get("id") if isinstance(m, dict) else None)
            active = getattr(m, "active", True)
            if mid and active is not False and not _GROQ_NOT_CHAT.search(mid):
                ids.append(mid)
    except Exception as e:
        logger.warning(f"Groq models.list: {str(e)[:160]}")
    ids.sort(key=lambda mid: (0 if "gpt-oss" in mid else 1 if "qwen" in mid else 2 if "llama" in mid else 3, mid))
    _groq_discovered.update(ts=now, models=ids)
    if ids:
        logger.info(f"Groq: доступные модели: {', '.join(ids[:8])}")
    return ids

def _groq_try(model: str, prompt: str, max_tokens: int, json_mode: bool):
    """Один запрос к одной модели Groq. Текст или None; фатальные ошибки (404/429/401) пробрасываются."""
    global _last_ai_provider
    reasoning = "gpt-oss" in model or "qwen3" in model
    fatal = re.compile(r"404|model_not_found|decommission|does not exist|429|rate.?limit|quota|401|403|invalid api key", re.I)
    for mult in (1, 3):                      # второй проход - если рассуждение съело весь бюджет
        budget = (max_tokens + (_REASONING_HEADROOM if reasoning else 0)) * mult
        base = dict(model=model, messages=[{"role": "user", "content": prompt}], max_tokens=budget, temperature=0.05)
        r = {"reasoning_effort": "low"} if "gpt-oss" in model else {}
        j = {"response_format": {"type": "json_object"}} if json_mode else {}
        combos, seen = [], set()
        for extra in ({**r, **j}, r, j, {}):
            k = repr(sorted(extra))
            if k not in seen:
                seen.add(k)
                combos.append(extra)
        resp = None
        for extra in combos:
            try:
                resp = groq_client.chat.completions.create(**base, **extra)
                break
            except Exception as e:
                if fatal.search(str(e)):
                    raise
                logger.warning(f"Groq {model}: параметры {sorted(extra)} не приняты ({str(e)[:100]}) - пробую проще")
        if resp is None:
            return None
        msg = resp.choices[0].message
        result = (getattr(msg, "content", None) or "").strip()
        cut = str(getattr(resp.choices[0], "finish_reason", "")) == "length"
        if result:
            if not cut:
                _ai_cache_set(prompt, result)    # оборванные ответы не кэшируем
            else:
                logger.warning(f"Groq {model}: ответ оборван по лимиту {budget} токенов")
            _last_ai_provider = f"groq:{model}" + (" (оборван)" if cut else "")
            return result
        if not cut:
            return None
        logger.warning(f"Groq {model}: пустой ответ из-за лимита {budget} токенов - повтор с большим")
    return None

def _groq_call(prompt: str, max_tokens: int = 400, json_mode: bool = False) -> str:
    """2. Groq Fallback -> Мгновенный переход на OpenRouter при ошибке/429."""
    if not get_ai_enabled():
        return ""
    if not groq_client:
        return _openrouter_call(prompt, max_tokens)

    tried: set[str] = set()

    def run(models: list[str]) -> str | None:
        for model in models:
            key = f"groq:{model}"
            if model in tried or _ai_is_blocked(key):
                continue
            tried.add(model)
            try:
                result = _groq_try(model, prompt, max_tokens, json_mode)
                if result:
                    return result
            except Exception as e:
                kind, secs, why = _classify_ai_error(str(e))
                if kind != "other":
                    _ai_block(key, secs, why)
                else:
                    logger.warning(f"Groq {model} error: {str(e)[:200]}")
        return None

    result = run(list(GROQ_MODELS))
    if not result:   # настроенные модели недоступны - пробуем то, что Groq отдаёт по ключу сейчас
        extra = [m for m in _groq_discover_models() if m not in GROQ_MODELS][:3]
        result = run(extra)
    return result if result else _openrouter_call(prompt, max_tokens)

# --- OpenRouter ----------------------------------------------------------------
_or_discovered: dict = {"ts": 0.0, "models": []}

def _openrouter_discover_models() -> list[str]:
    """Бесплатные (:free) модели OpenRouter прямо сейчас (кэш 6 ч): список бесплатных часто меняется."""
    now = time.time()
    if now - _or_discovered["ts"] < 21600:
        return _or_discovered["models"]
    ids: list[str] = []
    try:
        resp = openrouter_client.get("https://openrouter.ai/api/v1/models", timeout=15)
        if resp.status_code == 200:
            for m in resp.json().get("data", []):
                mid = m.get("id", "")
                pricing = m.get("pricing") or {}
                if mid.endswith(":free") or (str(pricing.get("prompt")) == "0" and str(pricing.get("completion")) == "0"):
                    if not re.search(r"vision|image|audio|embed|coder|guard", mid, re.I):
                        ids.append(mid)
    except Exception as e:
        logger.warning(f"OpenRouter models: {str(e)[:160]}")
    ids.sort(key=lambda mid: (0 if "gpt-oss" in mid else 1 if "llama-3.3" in mid else 2 if "nemotron" in mid else 3, mid))
    _or_discovered.update(ts=now, models=ids)
    if ids:
        logger.info(f"OpenRouter: бесплатные модели: {', '.join(ids[:6])}")
    return ids

def _openrouter_call(prompt: str, max_tokens: int = 400) -> str:
    """3. OpenRouter - только бесплатные модели; нерабочие запоминаются и пропускаются."""
    global _last_ai_provider
    if not get_ai_enabled():
        return ""
    if not openrouter_client:
        return ""

    tried: set[str] = set()

    def run(models: list[str]) -> str:
        for model in models:
            key = f"openrouter:{model}"
            if model in tried or _ai_is_blocked(key):
                continue
            tried.add(model)
            reasoning = bool(re.search(r"gpt-oss|nemotron|r1|qwen3|openrouter/free", model))
            payload = {"model": model, "messages": [{"role": "user", "content": prompt}],
                       "max_tokens": max_tokens + (_REASONING_HEADROOM if reasoning else 0), "temperature": 0.05}
            if "gpt-oss" in model:
                payload["reasoning"] = {"effort": "low"}
            try:
                resp = openrouter_client.post("https://openrouter.ai/api/v1/chat/completions", json=payload, timeout=40)
            except Exception as e:
                logger.warning(f"OpenRouter {model}: {str(e)[:160]}")
                continue
            if resp.status_code == 200:
                try:
                    choice = resp.json()["choices"][0]
                    result = ((choice.get("message") or {}).get("content") or "").strip()
                except Exception:
                    result = ""
                if result:
                    _ai_cache_set(prompt, result)
                    _last_ai_provider = f"openrouter:{model}"
                    return result
                logger.warning(f"OpenRouter {model}: пустой ответ")
                continue
            kind, secs, why = _classify_ai_error(f"{resp.status_code} {resp.text[:300]}")
            if resp.status_code == 400:
                kind, secs, why = "other", 3600, "запрос отклонён (400)"
            if kind == "other" and secs == 0:
                logger.warning(f"OpenRouter {model}: HTTP {resp.status_code}")
                continue
            _ai_block(key, secs, why)
        return ""

    result = run(list(OPENROUTER_MODELS))
    if not result:
        result = run([m for m in _openrouter_discover_models() if m not in OPENROUTER_MODELS][:3])
    return result


def _score_facts(news_items: list[dict]) -> tuple[int, list[str]]:
    """
    Считает суммарный вес фактов.
    Группирует новости по категории события (event), исключая дублирование веса 
    от публикации одной новости в нескольких СМИ.
    """
    total = 0
    events = []
    grouped_events: dict[str, dict] = {}
    
    for it in news_items:
        if it.get("is_opinion"):
            continue
        
        w = it.get("effective_weight", it.get("weight", 0))
        if w == 0:
            continue
            
        ev_type = it.get("event", "новость")
        # Берем только максимальный вес для каждого типа события
        if ev_type not in grouped_events or abs(w) > abs(grouped_events[ev_type].get("weight", 0)):
            grouped_events[ev_type] = {
                "weight": w,
                "age_min": it.get("age_min", 999),
                "item": it
            }
    
    for ev_type, data in grouped_events.items():
        w = data["weight"]
        age = data["age_min"]
        age_tag = f", {age:.0f}м назад" if age < NEWS_MAX_AGE_MINUTES else " (устарела)"
        total += w
        events.append(f"{ev_type} ({'+' if w > 0 else ''}{w}{age_tag})")
    
    return total, events

def _load_ai_memory() -> dict[str, dict]:
    raw = _rget(RK_AI_MEMORY)
    if raw:
        try:
            return json.loads(raw)
        except Exception:
            pass
    return {}

def _save_ai_memory(mem: dict) -> None:
    _rset(RK_AI_MEMORY, json.dumps(mem, ensure_ascii=False))

def get_ai_category_multiplier(event_type: str) -> float:
    """Адаптивный множитель веса новости на основе точности ИИ в прошлом."""
    mem = _load_ai_memory()
    stats = mem.get(event_type)
    if not stats or stats.get("total", 0) < 5:
        return 1.0
    
    accuracy = stats.get("hits", 0) / stats["total"]
    if accuracy >= 0.75:
        return 1.25  # Повышаем доверие
    elif accuracy < 0.50:
        return 0.50  # Понижаем доверие, т.к. ИИ часто ошибался
    return 1.0

def update_ai_memory_stat(event_type: str, is_hit: bool) -> None:
    if not event_type or event_type == "нет событий":
        return
    mem = _load_ai_memory()
    stats = mem.setdefault(event_type, {"hits": 0, "total": 0})
    stats["total"] += 1
    if is_hit:
        stats["hits"] += 1
    _save_ai_memory(mem)

async def ai_check_relevance(title: str, ticker: str, company_name: str) -> bool:
    if not get_ai_enabled():
        return False
    if not _ai_provider_available():
        return False

    prompt = (
        f'Заголовок новости: "{title}"\n'
        f'Компания: {company_name} (тикер {ticker}), Россия, фондовый рынок MOEX.\n'
        f'Эта новость напрямую касается именно этой компании или прямо влияет на неё? '
        f'Ответь одним словом: да или нет.'
    )
    try:
        loop = asyncio.get_event_loop()
        await _ai_rate_limiter.acquire()
        raw = await loop.run_in_executor(
            None, lambda: _gemini_call(prompt)
        )
        answer = raw.strip().lower()
        return answer.startswith("да")
    except Exception as e:
        logger.debug(f"ai_check_relevance error: {e}")
        return False

_macro_snapshot_cache: dict = {}
_macro_snapshot_ts: float = 0.0

async def get_macro_snapshot() -> dict:
    """Общий макро-фон (USD/RUB, нефть Brent, золото) с изменением за ~1 час.
    Кэшируется на 5 минут - фон одинаковый для всех тикеров в одном цикле
    скана, нет смысла дёргать Tinkoff по 3 запроса на каждый анализ."""
    global _macro_snapshot_cache, _macro_snapshot_ts
    now = time.time()
    if _macro_snapshot_cache and now - _macro_snapshot_ts < 300:
        return _macro_snapshot_cache

    snapshot = {"usd_rub": None, "usd_rub_chg_pct": None,
                "brent": None, "brent_chg_pct": None,
                "gold": None, "gold_chg_pct": None}

    try:
        usd_rub = await _get_usd_rub()
        if usd_rub:
            snapshot["usd_rub"] = round(usd_rub, 2)
    except Exception as e:
        logger.debug(f"macro_snapshot usd_rub: {e}")

    async def _driver_change(code: str) -> tuple[float | None, float | None]:
        info = FUTURES.get(code)
        if not info:
            return None, None
        figi = info[0]
        if not figi or _is_placeholder_figi(figi):
            return None, None
        try:
            df_d = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_15_MIN", 20)
            if df_d is None or len(df_d) < 5:
                return None, None
            last = float(df_d["close"].iloc[-1])
            past = float(df_d["close"].iloc[-5])
            chg = (last - past) / past * 100 if past else None
            return round(last, 2), (round(chg, 2) if chg is not None else None)
        except Exception:
            return None, None

    try:
        brent_last, brent_chg = await _driver_change("BRU6")
        snapshot["brent"] = brent_last
        snapshot["brent_chg_pct"] = brent_chg
    except Exception as e:
        logger.debug(f"macro_snapshot brent: {e}")

    try:
        gold_last, gold_chg = await _driver_change("GDU6")
        snapshot["gold"] = gold_last
        snapshot["gold_chg_pct"] = gold_chg
    except Exception as e:
        logger.debug(f"macro_snapshot gold: {e}")

    _macro_snapshot_cache = snapshot
    _macro_snapshot_ts = now
    return snapshot

async def ai_evaluate_news(news_items: list[dict], ticker: str, sector: str,
                           tech_signal: str, tech_score: int,
                           price_anomaly: dict = None,
                           edisclosure_items: list = None,
                           htf_trend: dict = None,
                           cal_check: dict = None,
                           div_check: dict = None) -> dict:
    """
    ПОЛНАЯ AI ОЦЕНКА новостного и макро-фона.

    В отличие от старой версии, ИИ теперь получает не только пред-отфильтрованные
    по ключевым словам "факты", а весь собранный контекст: свежие новости по
    компании/сектору/товарным рынкам/макро (без предварительной фильтрации),
    дивидендный календарь и отсечки, ближайшие события календаря (ЦБ, отчёты),
    и текущий макро-фон (USD/RUB, Brent, золото) с изменением за последний час.

    ИИ отдаёт JSON с confidence (0-100%) и weight (-10..10) - насколько фон
    подтверждает/противоречит тех. сигналу. ИИ НЕ может выставить BLOCKED -
    жёсткая блокировка (дивиденды, отмены) остаётся на детерминированных
    правилах ниже (blocking_found), чтобы гарантированные механические
    события (гэп на отсечке) не зависели от того, "поверил" ли в них ИИ.
    """
    if not get_ai_enabled():
        return {"summary": "", "ai_label": "", "ai_weight": 0}

    ticker = normalize_ticker(ticker)
    is_long  = "LONG" in tech_signal
    is_short = "SHORT" in tech_signal or "ВЫХОД" in tech_signal
    has_signal = is_long or is_short

    all_facts = []
    if edisclosure_items:
        all_facts.extend([it for it in edisclosure_items if it.get("age_min", 999) <= NEWS_MAX_AGE_MINUTES])
    # 🟢 sustained_fact (дивиденды/байбек/допэмиссия и т.д., см. EVENT_DURATION_DAYS)
    # намеренно "старше" NEWS_MAX_AGE_MINUTES - у них своя длительность
    # действия, поэтому обычный фильтр свежести к ним не применяется.
    rss_facts = [it for it in (news_items or [])
                 if it.get("is_fact") and not it.get("is_opinion")
                 and (it.get("source") == "sustained_fact" or it.get("age_min", 999) <= NEWS_MAX_AGE_MINUTES)]
    all_facts.extend(rss_facts)

    # Веса фактов от regex/классификатора заданы в АБСОЛЮТНОМ знаке (бычья новость +, медвежья -),
    # а фильтр ниже читает вес как "подтверждает (+) / противоречит (-) сигналу". Для SHORT/ВЫХОД
    # без разворота знака плохая новость блокировала шорт, а хорошая его "подтверждала".
    # Элементы с relative=True (календарь/дивиденды) уже заданы относительно сигнала.
    if is_short:
        def _to_signal_relative(it: dict) -> dict:
            if it.get("relative"):
                return it
            c = dict(it)
            if "weight" in c:
                c["weight"] = -c["weight"]
            if "effective_weight" in c:
                c["effective_weight"] = -c["effective_weight"]
            return c
        all_facts = [_to_signal_relative(it) for it in all_facts]

    all_facts.sort(key=lambda x: (-abs(x.get("effective_weight", x.get("weight", 0))), x.get("age_min", 999)))
    fact_weight, fact_events = _score_facts(all_facts)

    event_type = fact_events[0].split(" (")[0] if fact_events else "нет событий"
    multiplier = get_ai_category_multiplier(event_type)
    fact_weight = int(round(fact_weight * multiplier))

    event_weight = fact_weight
    llm_summary = ""
    movement_explained = False
    confidence = 100
    horizon = "intraday"
    ai_skip_reason = ""

    # 🟢 Раньше ИИ вызывался только если keyword-фильтр уже нашёл "факт" и
    # (была аномалия цены ИЛИ раскрытие информации ИЛИ вес выше порога) -
    # то есть почти всегда пропускался, и дивиденды/ЦБ/нефть/золото/доллар
    # в промпт вообще не попадали. Теперь ИИ вызывается на каждый сигнал,
    # если включён и есть хотя бы один провайдер (Gemini/Groq/OpenRouter - каскад _gemini_call).
    should_call_ai = _ai_provider_available()

    if should_call_ai:
        company_name = MOEX_STOCKS.get(ticker, ("", ticker, ""))[1]

        # 🟢 Явно помечаем SCOPE каждой новости - раньше промпт содержал
        # голый список заголовков без указания, к чему они относятся, и ИИ
        # мог принять секторальную/товарную/общерыночную новость за новость
        # именно об этой компании ("прикручивал не туда"). Теперь каждая
        # строка помечена, откуда она и какой у неё охват - у ИИ нет
        # возможности спутать источник, только неверно его использовать.
        def _scope_label(it: dict) -> str:
            if it.get("source") == "calendar":
                return "КАЛЕНДАРЬ"
            if it.get("source") == "dividends":
                return "ДИВИДЕНДЫ"
            if it.get("is_macro"):
                return "МАКРО РФ/МИР (не про конкретную компанию)"
            if it.get("is_commodity"):
                return "ТОВАРНЫЙ РЫНОК (не про конкретную компанию)"
            if it.get("is_sector_news"):
                return f"СЕКТОР {sector} (не факт про именно эту компанию)"
            if it.get("is_specific"):
                return f"КОМПАНИЯ {ticker}"
            return f"ОБЩЕЕ ПО РЫНКУ (возможно не про {ticker})"

        # Топ-8 самых свежих новостей из ВСЕХ источников (компания, сектор,
        # товарные рынки, макро) - без предварительной обрезки по keyword-фильтру,
        # чтобы ИИ видел полную картину, а не только то, что совпало с шаблонами.
        # 🟢 Раньше топ-8 выбирались только по свежести (age_min), из-за чего
        # реальный факт про саму компанию мог вытесняться потоком свежего,
        # но менее важного фона (сектор/товар/макро). Теперь сначала идут
        # факты именно про компанию и календарь/дивиденды (приоритет 0),
        # затем сектор/товарный рынок (1), затем общий макро-фон (2) -
        # и только внутри каждой группы сортировка по свежести.
        def _scope_priority(it: dict) -> int:
            if it.get("source") in ("calendar", "dividends") or it.get("is_specific"):
                return 0
            if it.get("is_sector_news") or it.get("is_commodity"):
                return 1
            if it.get("is_macro"):
                return 2
            return 1

        sorted_news = sorted(
            news_items or [],
            key=lambda x: (_scope_priority(x), x.get("age_min", 999)),
        )[:8]
        if sorted_news:
            news_text = "\n".join(
                f"- [{_scope_label(it)}, {it.get('age_min', 0):.0f}мин назад] {news_display_text(it, 200)}{news_tags(it)}"
                for it in sorted_news
            )
        else:
            news_text = "(свежих новостей не найдено)"

        calendar_lines = []
        if cal_check and cal_check.get("warning"):
            calendar_lines.append(f"Календарь событий (ЦБ/отчёты/санкции): {cal_check['warning']}")
        if div_check and div_check.get("dividend_info"):
            calendar_lines.append(f"Дивиденды: {div_check['dividend_info']}")
        calendar_text = "\n".join(calendar_lines) if calendar_lines else "(значимых календарных событий нет)"

        macro_text = "(макро-данные недоступны)"
        try:
            macro_snapshot = await get_macro_snapshot()
        except Exception:
            macro_snapshot = {}
        if macro_snapshot:
            parts = []
            if macro_snapshot.get("usd_rub") is not None:
                chg = macro_snapshot.get("usd_rub_chg_pct")
                parts.append(f"USD/RUB {macro_snapshot['usd_rub']}" + (f" ({chg:+.2f}% за час)" if chg is not None else ""))
            if macro_snapshot.get("brent") is not None:
                chg = macro_snapshot.get("brent_chg_pct")
                parts.append(f"Нефть Brent {macro_snapshot['brent']}" + (f" ({chg:+.2f}% за час)" if chg is not None else ""))
            if macro_snapshot.get("gold") is not None:
                chg = macro_snapshot.get("gold_chg_pct")
                parts.append(f"Золото {macro_snapshot['gold']}" + (f" ({chg:+.2f}% за час)" if chg is not None else ""))
            if parts:
                macro_text = "; ".join(parts)

        geo_lines = []
        try:
            _mod = get_sector_modifier_for_ticker(sector)
            if _mod and _mod.get("direction") in ("bullish", "bearish"):
                _dl = round((_mod["expires_at"] - time.time()) / 86400, 1)
                geo_lines.append(f"Активный фактор сектора {sector}: "
                                 f"{'БЫЧИЙ' if _mod['direction'] == 'bullish' else 'МЕДВЕЖИЙ'}, сила {_mod['strength']}/10, "
                                 f"ещё ~{_dl} дн. - {_mod.get('reason', '')}")
            for _ev in get_cached_digest_events(sector, limit=3):
                _imp = next((i for i in _ev["impacts"] if i["sector"] == sector), None)
                if _imp:
                    geo_lines.append(f"- [{_ev['region']}] {_ev['headline_ru']} -> {sector}: "
                                     f"{'бычье' if _imp['direction'] == 'bullish' else 'медвежье'} {_imp['strength']}/10 "
                                     f"({_ev['horizon']}): {_imp['reason_ru']}")
            _imoex_chg = await _imoex_day_change()
            if _imoex_chg is not None:
                geo_lines.append(f"IMOEX за последнюю сессию: {_imoex_chg:+.2f}%")
            _sm = _sector_move_last.get(sector)
            if _sm and time.time() - _sm[0] < 3600:
                geo_lines.append(f"Сектор {sector} за последнюю сессию: {_sm[1]:+.2f}% (в среднем по бумагам)")
        except Exception as _geo_err:
            logger.debug(f"ai_evaluate_news geo context: {_geo_err}")
        geo_text = "\n".join(geo_lines) if geo_lines else "(активных мировых/секторальных факторов нет)"

        prompt = f"""Ты - строгий финансовый аналитик МосБиржи (MOEX).

Компания: {company_name} ({ticker}), профильный сектор: {sector}
Технический сигнал: {tech_signal} (score {tech_score})

Свежие новости (компания/сектор/товарные рынки/макро):
{news_text}

Календарь и дивиденды:
{calendar_text}

Макро-фон:
{macro_text}

Мировой и секторальный фон (дайджест новостей мира и РФ, активные факторы):
{geo_text}

Задание:
В конце строки новости в квадратных скобках стоят метки: факт / СЛУХ / МНЕНИЕ, событие и его стадия
(решено / рекомендовано / планируется), число независимых источников и «НЕ ПОДТВЕРЖДЕНО». Слух, мнение и «планируется»
НЕ являются свершившимся фактом - вес по ним должен быть малым. «Пересказ движения цены» - это следствие, а не причина:
не используй его как подтверждение сигнала. Если компания упомянута вскользь или это дочерняя структура - это не событие
самой компании.

Каждая новость помечена своим охватом в квадратных скобках: КОМПАНИЯ {ticker} -
факт именно про эту компанию; СЕКТОР/ТОВАРНЫЙ РЫНОК/МАКРО - общий фон, который
может влиять на компанию косвенно, но НЕ является событием, произошедшим с
именно этой компанией. ВАЖНО: никогда не пиши в summary, что новость с меткой
СЕКТОР/ТОВАРНЫЙ РЫНОК/МАКРО произошла "с {company_name}" или "у {ticker}" -
такие новости только про общий фон отрасли/рынка, а не про саму компанию.
Если единственная информация - это общий фон без событий именно по компании,
confidence не должен быть высоким просто потому что новость выглядит важной -
она должна быть релевантна именно {company_name}, а не рынку в целом.

Оцени, насколько ВСЯ эта картина (новости + календарь + дивиденды + макро-фон)
ПОДТВЕРЖДАЕТ или ПРОТИВОРЕЧИТ техническому сигналу {tech_signal} по {company_name}.
Направление сигнала важно: для LONG позитивный фон подтверждает (+), негативный противоречит (-);
для SHORT/ВЫХОД наоборот - негативный фон подтверждает (+), позитивный противоречит (-).
Учитывай новости не только про саму компанию, но и про её сектор, товарные
рынки (нефть/газ/золото - если компания сырьевая) и общий макро-фон (курс
рубля, ставка ЦБ), если они значимы для этой конкретной бумаги.
Не пытайся полностью заблокировать сигнал - только оцени силу подтверждения
(жёсткая блокировка по дивидендам/отменам уже выполняется отдельно, до тебя).

ВАЖНО про горизонт: эта сделка держится ВНУТРИ ДНЯ, максимум 5-10 часов, не
дольше. Определи, когда новость реально повлияет на цену:
- immediate: эффект уже происходит или произойдёт в ближайший час
- intraday: эффект развернётся в течение сегодняшней сессии (1-8 часов)
- swing: эффект реальный, но раскроется за несколько дней, не сегодня
- background: общий информационный фон без конкретного момента влияния на
  цену (например "Германия рассматривает переход на геотермальную энергию
  к 2050 году" - это НЕ должно двигать вес сегодняшней сделки по газовой
  компании, даже если тема формально релевантна сектору)
Если horizon = "background" или "swing" - вес должен быть близок к 0 или
умеренным, а не полным, ПОСКОЛЬКУ ЭТА СДЕЛКА ЗАКРОЕТСЯ СЕГОДНЯ и не
доживёт до момента, когда такая новость реально что-то изменит.

Ответь СТРОГО в формате JSON:
{{
  "confidence": число от 0 до 100 (насколько фон релевантен и достоверен),
  "weight": число от -10 до 10 (насколько фон ПОДТВЕРЖДАЕТ (+) или ПРОТИВОРЕЧИТ (-) сигналу),
  "horizon": "immediate" | "intraday" | "swing" | "background",
  "explains_movement": true/false,
  "summary": "одно короткое предложение на русском, что решило дело"
}}"""

        try:
            loop = asyncio.get_event_loop()
            await _ai_rate_limiter.acquire()
            raw = await loop.run_in_executor(None, lambda: _gemini_call(prompt))
            
            m = re.search(r'\{.*\}', raw, re.DOTALL)
            if m:
                obj = json.loads(m.group(0))
                confidence = int(obj.get("confidence", 50))
                llm_w = int(obj.get("weight", fact_weight))
                llm_summary = str(obj.get("summary", ""))
                movement_explained = bool(obj.get("explains_movement", False))
                horizon = str(obj.get("horizon", "intraday")).strip().lower()
                if horizon not in ("immediate", "intraday", "swing", "background"):
                    horizon = "intraday"

                # 🎯 ФИЛЬТР ГАЛЛЮЦИНАЦИЙ: Если уверенность < 70% — зануляем вес новости!
                if confidence < 70:
                    event_weight = 0
                    llm_summary = f"Косвенный новостной фон (уверенность ИИ {confidence}%)"
                else:
                    event_weight = max(-10, min(10, (fact_weight + llm_w) // 2))

                # 🟢 Горизонт: сделка живёт максимум 5-10 часов, поэтому новость,
                # эффект которой раскроется через дни (swing) или вообще не имеет
                # конкретного момента влияния (background), не должна двигать вес
                # так же сильно, как то, что реально повлияет сегодня. Раньше ИИ
                # мог дать вес -6 на новость про энергопереход Германии к 2050
                # году просто потому что тема формально "про сектор".
                horizon_mult = {"immediate": 1.0, "intraday": 1.0, "swing": 0.4, "background": 0.0}[horizon]
                if horizon_mult < 1.0 and event_weight != 0:
                    old_weight = event_weight
                    event_weight = int(round(event_weight * horizon_mult))
                    if horizon == "background":
                        llm_summary = f"{llm_summary} [фон без горизонта влияния - вес занулён]".strip()
                    elif old_weight != event_weight:
                        llm_summary = f"{llm_summary} [horizon={horizon}, вес снижен]".strip()
        except Exception as parse_err:
            ai_skip_reason = f"ai_parse_error({parse_err})"

    final_weight = event_weight
    min_score_required = get_bot_settings()["min_tech_score_confirmed"]
    is_tech_too_weak = tech_score < min_score_required
    blocking_found = [it["event"] for it in all_facts if it.get("effective_weight", it.get("weight", 0)) <= -8]

    if blocking_found and has_signal:
        filter_status = "BLOCKED"
    elif not has_signal and abs(final_weight) >= 8:
        filter_status = "NEWS_ONLY"
    elif not has_signal:
        filter_status = "NO_SIGNAL"
    elif final_weight >= 3:
        filter_status = "WEAK" if is_tech_too_weak else "CONFIRMED"
    elif final_weight >= -2:
        filter_status = "WEAK" if is_tech_too_weak else "CONFIRMED"
    else:
        filter_status = "BLOCKED"

    status_map = {
        "CONFIRMED": "🟩 LONG CONFIRMED" if is_long else "🟥 ВЫХОД CONFIRMED",
        "WEAK":      "🟡 LONG WEAK" if is_long else "🟡 ВЫХОД WEAK",
        "BLOCKED":   "🚫 BLOCKED",
        "NO_SIGNAL": tech_signal,
        # 🟢 Раньше отсутствовал в карте -> проваливался в tech_signal и
        # незаметно пропадал. NEWS_ONLY - это оповещение без техники, поэтому
        # направление берём из знака веса, а не из is_long/is_short (их нет).
        "NEWS_ONLY": ("📢 LONG (по новостям, без техники)" if final_weight > 0
                      else "📢 SHORT (по новостям, без техники)"),
    }
    confirmed = status_map.get(filter_status, tech_signal)

    return {
        "event_type": event_type, "event_weight": final_weight,
        "filter_status": filter_status, "summary": llm_summary,
        "confidence": confidence, "confirmed": confirmed, "horizon": horizon,
        "movement_explained": movement_explained, "ai_skip_reason": ai_skip_reason,
}

async def ai_classify_news_impact(headline: str, ticker: str) -> dict:
    """Оценка влияния заголовка для /news. Сначала regex (FACT_PATTERNS) - работает всегда,
    даже при /ai off; ИИ добавляется только для заголовков, которых regex не знает.
    Раньше при выключенном ИИ возвращался словарь без sentiment/score, и /news падал с KeyError."""
    text = headline.lower()
    weight = 0
    event  = ""
    for pattern, event_label, w, is_corp in FACT_PATTERNS:
        if len(pattern) <= 4 and re.fullmatch(r'[a-z0-9]+', pattern):
            if re.search(r'\b' + re.escape(pattern) + r'\b', text):
                weight = w
                event  = event_label
                break
        elif pattern in text:
            weight = w
            event  = event_label
            break
    if weight == 0 and get_ai_enabled() and _ai_provider_available():
        company_name = MOEX_STOCKS.get(ticker.upper(), ("", ticker, ""))[1]
        prompt = (f'Новость для {ticker} ({company_name}): "{headline}"\n'
                  f'Определи влияние. Ответь строго JSON: {{"event": "описание", "weight": число от -10 до 10}}')
        try:
            loop = asyncio.get_event_loop()
            await _ai_rate_limiter.acquire()
            raw  = await loop.run_in_executor(
                None, lambda: _gemini_call(prompt)
            )
            m = re.search(r'\{.*\}', raw, re.DOTALL)
            obj = json.loads(m.group(0)) if m else {}
            weight = int(obj.get("weight", 0))
            event  = obj.get("event", event)
        except Exception as e:
            logger.debug(f"ai_classify_news_impact AI: {e}")
    sentiment = "позитив" if weight > 2 else ("негатив" if weight < -2 else "нейтрально")
    return {"sentiment": sentiment, "score": min(10, abs(weight)),
            "asset": ticker, "weight": weight, "event": event}

async def ai_trade_review(
    ticker: str, direction: str, entry: float,
    sl: float, tp1: float, tp2: float, tp3: float,
    tech_score: int, filter_status: str,
    news_items: list[dict], meta: dict,
) -> str:
    """
    AI мини-ревью сделки в момент входа.
    Анализирует: индикаторы, уровни, новости, R/R - даёт короткое заключение.
    Возвращает строку для вставки в сообщение 'Сделка открыта'.
    """
    if not _ai_provider_available():
        return ""

    is_long   = direction == "LONG"
    risk      = abs(entry - sl)
    rr2       = round(abs(tp2 - entry) / risk, 1) if risk > 0 else 0
    company   = MOEX_STOCKS.get(ticker.upper(), ("", ticker, ""))[1]
    direction_ru = "LONG (покупка)" if is_long else "SHORT (продажа)"

    news_lines = ""
    if news_items:
        top = news_items[:3]
        news_lines = "\n".join(f"- {news_display_text(it, 150)}" for it in top)
    else:
        news_lines = "нет свежих новостей"

    mtf = meta.get("mtf_trends", {})
    mtf_str = ""
    if mtf:
        mtf_str = f"15m: {mtf.get('15m','?')} | 1h: {mtf.get('1h','?')} | 4h: {mtf.get('4h','?')}"

    htf_trend    = meta.get("htf_trend", "")
    imoex_regime = meta.get("imoex_regime", "")
    context_lines = []
    if mtf_str:
        context_lines.append(f"MTF тренды: {mtf_str}")
    if htf_trend:
        context_lines.append(f"Старший таймфрейм (HTF): {htf_trend}")
    if imoex_regime:
        context_lines.append(f"Режим рынка IMOEX: {imoex_regime}")
    context_str = "\n".join(context_lines) if context_lines else "нет данных о трендах"

    prompt = f"""Ты торговый ассистент. Трейдер только что открыл сделку на Московской бирже.

СДЕЛКА:
Тикер: {ticker} ({company})
Направление: {direction_ru}
Вход: {fmt_price(entry)} ₽
SL: {sl:.2f} ₽ (риск {abs(entry-sl)/entry*100:.2f}%)
TP1: {fmt_price(tp1)} | TP2: {fmt_price(tp2)} | TP3: {fmt_price(tp3)}
R/R к TP2: 1:{rr2}

ТЕХНИЧЕСКИЙ КОНТЕКСТ:
Оценка сигнала: {tech_score}/100
Фильтр: {filter_status}
{context_str}

НОВОСТИ И КОНТЕКСТ РЫНКА (компания, сектор, макро):
{news_lines}

Дай короткое заключение (3-4 предложения максимум):
1. Подтверждают ли новости и тренд направление сделки?
2. Главный риск этой сделки прямо сейчас.
3. На что обратить внимание - TP1 или выход если цена пойдёт против.

Отвечай на русском, коротко и конкретно. Без воды. Если данных по трендам или
новостям реально нет - так и скажи, не выдумывай."""

    try:
        loop = asyncio.get_event_loop()
        await _ai_rate_limiter.acquire()
        raw  = await loop.run_in_executor(None, lambda: _gemini_call(prompt))
        if raw and len(raw) > 20:
            return raw.strip()
    except Exception as e:
        logger.debug(f"ai_trade_review error: {e}")
    return ""

def _safe_vol_ratio(val, default: float = 1.0) -> float:
    """Безопасно конвертирует vol_ratio: NaN/None/0 → default.
    Обычный `x or default` НЕ работает для NaN (bool(NaN) == True)."""
    try:
        f = float(val)
        if pd.isna(f) or f <= 0:
            return default
        return f
    except (TypeError, ValueError):
        return default

def calculate_indicators(df: pd.DataFrame, tf: str = "15m") -> pd.DataFrame:
    df = df.copy()
    close = df["close"]
    is_intraday = tf in INTRADAY_TFS

    if is_intraday:
        df["ema9"] = ta.ema(close, length=9)
        df["ema20"] = ta.ema(close, length=20)
        df["ema50"] = ta.ema(close, length=50)
        df["ema200"] = ta.ema(close, length=200) if len(df) >= 200 else np.nan
    else:
        df["ema20"] = ta.ema(close, length=20)
        df["ema50"] = ta.ema(close, length=50)
        df["ema200"] = ta.ema(close, length=200)

    rsi_len = 7 if tf == "5m" else (9 if tf == "15m" else 14)
    df["rsi"] = ta.rsi(close, length=rsi_len)

    if is_intraday:
        macd = ta.macd(close, fast=8, slow=17, signal=9)
        macd_key, macd_s, macd_h = "MACD_8_17_9", "MACDs_8_17_9", "MACDh_8_17_9"
    else:
        macd = ta.macd(close, fast=12, slow=26, signal=9)
        macd_key, macd_s, macd_h = "MACD_12_26_9", "MACDs_12_26_9", "MACDh_12_26_9"
    if macd is not None:
        df["macd"] = macd.get(macd_key, np.nan)
        df["macd_signal"] = macd.get(macd_s, np.nan)
        df["macd_hist"] = macd.get(macd_h, np.nan)

    atr_len = 7 if is_intraday else 14
    df["atr"] = ta.atr(df["high"], df["low"], close, length=atr_len)

    bb = ta.bbands(close, length=20, std=2)
    if bb is not None:
        df["bb_upper"] = bb.get("BBU_20_2.0", np.nan)
        df["bb_lower"] = bb.get("BBL_20_2.0", np.nan)
        df["bb_mid"] = bb.get("BBM_20_2.0", np.nan)

    df["vol_ma20"] = ta.sma(df["volume"], length=20)
    df["vol_ratio"] = df["volume"] / df["vol_ma20"].replace(0, np.nan)

    if is_intraday and "volume" in df.columns:
        try:
            ts_col = pd.to_datetime(df["timestamp"])
            if ts_col.dt.tz is None:
                ts_col = ts_col.dt.tz_localize("UTC")
            df["timestamp_msk"] = ts_col.dt.tz_convert("Europe/Moscow")
        except Exception:
            df["timestamp_msk"] = pd.to_datetime(df["timestamp"], utc=True).dt.tz_convert("Europe/Moscow")
        df["date_msk"] = df["timestamp_msk"].dt.date
        df["day_open"] = df.groupby("date_msk")["open"].transform("first")
        tp = (df["high"] + df["low"] + df["close"]) / 3
        df["_tp_vol"] = tp * df["volume"]
        cum_vol = df.groupby("date_msk")["volume"].cumsum()
        cum_tpv = df.groupby("date_msk")["_tp_vol"].cumsum()
        df["vwap"] = cum_tpv / cum_vol.replace(0, np.nan)
        df["vwap_dev"] = (close - df["vwap"]) / df["vwap"] * 100
        df = df.drop(columns=["_tp_vol"])

    return df

def get_previous_day_levels(df: pd.DataFrame) -> dict:
    if "timestamp" not in df.columns or len(df) < 50:
        return {}
    try:
        df2 = df.copy()
        df2["ts"] = pd.to_datetime(df2["timestamp"])
        try:
            df2["date"] = df2["ts"].dt.tz_convert("Europe/Moscow").dt.date
        except Exception:
            df2["date"] = df2["ts"].dt.date

        daily = df2.groupby("date").agg(
            high=("high", "max"),
            low=("low", "min"),
            close=("close", "last"),
            open=("open", "first"),
        ).reset_index().sort_values("date")

        if len(daily) < 2:
            return {}

        prev = daily.iloc[-2]
        today_open = float(daily.iloc[-1]["open"]) if len(daily) >= 1 else None

        pdh = float(prev["high"])
        pdl = float(prev["low"])
        pdc = float(prev["close"])
        pdm = round((pdh + pdl) / 2, 4)
        gap_pct = 0.0
        if today_open:
            gap_pct = round((today_open - pdc) / pdc * 100, 2)

        return {
            "pdh": round(pdh, 4),
            "pdl": round(pdl, 4),
            "pdc": round(pdc, 4),
            "pdm": round(pdm, 4),
            "gap_pct": gap_pct,
            "today_open": round(today_open, 4) if today_open else None,
            "range": round(pdh - pdl, 4),
        }
    except Exception as e:
        logger.debug(f"PDL calc error: {e}")
        return {}

def get_pd_level_context(levels: dict, price: float) -> tuple[str, float]:
    if not levels or not price:
        return "", 0.0
    touch_zone = 0.0015
    for name, val in [("PDH", levels.get("pdh", 0)),
                       ("PDL", levels.get("pdl", 0)),
                       ("PDC", levels.get("pdc", 0)),
                       ("PDM", levels.get("pdm", 0))]:
        if not val:
            continue
        dist_pct = abs(price - val) / val
        if dist_pct <= touch_zone:
            return name, round((price - val) / val * 100, 3)
    return "", 0.0

async def get_tf_trend_state(ticker: str, figi: str, tf: str) -> str:
    """Возвращает строку-метку тренда для указанного таймфрейма через EMA20/EMA50."""
    interval, _, limit = TF_MAP.get(tf, TF_MAP["15m"])
    cache_key = f"tf_trend_{ticker}_{tf}"
    now = time.time()
    if cache_key in _cache and now - _cache[cache_key]["ts"] < 600:
        return _cache[cache_key]["val"]
    try:
        df = await fetch_candles_tinkoff(figi, interval, min(limit, 100))
        if df is None or len(df) < 30:
            return "неизвестно"
        close_s = df["close"]
        ema20 = float(ta.ema(close_s, length=20).iloc[-1] or 0)
        ema50 = float(ta.ema(close_s, length=50).iloc[-1] or 0)
        price = float(close_s.iloc[-1])
        if price > ema20 > ema50:
            label = f"📈 {tf.upper()}: бычий"
        elif price < ema20 < ema50:
            label = f"📉 {tf.upper()}: медвежий"
        else:
            label = f"↔️ {tf.upper()}: боковик"
        _cache[cache_key] = {"val": label, "ts": now}
        return label
    except Exception as e:
        logger.debug(f"tf_trend {ticker} {tf}: {e}")
        return "неизвестно"

async def get_htf_trend(ticker: str, figi: str, base_tf: str) -> dict:
    htf_map = {"5m": "15m", "15m": "1h", "1h": "1d", "4h": "1d"}
    htf = htf_map.get(base_tf, "1h")
    interval, _, limit = TF_MAP.get(htf, TF_MAP["1h"])

    cache_key = f"htf_{ticker}_{htf}"
    now = time.time()
    if cache_key in _cache and now - _cache[cache_key]["ts"] < 900:
        return _cache[cache_key]["val"]

    default = {"trend": "neutral", "label": "❓ HTF неизвестен", "htf": htf,
                "ema20": 0, "ema50": 0, "price": 0}
    try:
        df = await fetch_candles_tinkoff(figi, interval, limit, ttl=900)
        if (df is None or len(df) < 30) and htf in ("1h", "1d"):
            try:
                _df_m = await fetch_candles_moex(ticker, interval, limit)
                if _df_m is not None and len(_df_m) >= 30:
                    df = _df_m
            except Exception:
                pass
        if df is None or len(df) < 30:
            _data_fail("htf", ticker)
            return default

        close_s = df["close"]
        ema20 = float(ta.ema(close_s, length=20).iloc[-1] or 0)
        ema50 = float(ta.ema(close_s, length=50).iloc[-1] or 0)
        price_htf = float(close_s.iloc[-1])

        if price_htf > ema20 > ema50:
            ema50_series = ta.ema(close_s, length=50)
            ema50_vals = ema50_series.dropna()
            slope = (float(ema50_vals.iloc[-1]) - float(ema50_vals.iloc[-10])) / float(ema50_vals.iloc[-10]) * 100 if len(ema50_vals) >= 10 else 0
            trend = "bull" if slope > 0 else "neutral"
            label = f"📈 {htf.upper()}: бычий тренд"
        elif price_htf < ema20 < ema50:
            trend = "bear"
            label = f"📉 {htf.upper()}: медвежий тренд"
        else:
            trend = "neutral"
            label = f"↔️ {htf.upper()}: боковик"

        result = {"trend": trend, "label": label, "htf": htf,
                  "ema20": round(ema20, 4), "ema50": round(ema50, 4), "price": round(price_htf, 4)}
        _cache[cache_key] = {"val": result, "ts": now}
        return result
    except Exception as e:
        logger.debug(f"HTF {ticker} {htf}: {e}")
        return default

def detect_macd_divergence(df: pd.DataFrame) -> str:
    if "macd_hist" not in df.columns or len(df) < 20:
        return ""
    recent = df.tail(30).dropna(subset=["macd_hist"])
    if len(recent) < 15:
        return ""

    macd_vals  = recent["macd_hist"].values
    lows       = recent["low"].values
    highs      = recent["high"].values

    def local_extrema(arr, order=3):
        maxima, minima = [], []
        for i in range(order, len(arr) - order):
            if arr[i] == min(arr[i-order:i+order+1]): minima.append(i)
            if arr[i] == max(arr[i-order:i+order+1]): maxima.append(i)
        return maxima, minima

    _, minima = local_extrema(lows)
    maxima, _ = local_extrema(highs)

    if len(minima) >= 2:
        i1, i2 = minima[-2], minima[-1]
        price_lower  = lows[i2] < lows[i1] * 0.999
        macd_higher  = macd_vals[i2] > macd_vals[i1] + 0.0001
        if price_lower and macd_higher:
            return "🔄 Бычья дивергенция MACD - разворот вверх"

    if len(maxima) >= 2:
        i1, i2 = maxima[-2], maxima[-1]
        price_higher = highs[i2] > highs[i1] * 1.001
        macd_lower   = macd_vals[i2] < macd_vals[i1] - 0.0001
        if price_higher and macd_lower:
            return "🔄 Медвежья дивергенция MACD - разворот вниз"

    return ""

def get_session_phase() -> dict:
    now_utc  = datetime.now(timezone.utc)
    msk_hour = (now_utc.hour + 3) % 24
    msk_min  = now_utc.minute
    msk_time = msk_hour * 60 + msk_min
    weekday  = now_utc.weekday()

    if weekday >= 5:
        return {"phase": "closed", "label": "🔴 Выходной", "trade": False,
                "enter": False, "warning": "Рынок закрыт"}

    # Расписание фондового рынка Мосбиржи с 14.09.2026: утро 6:50-9:00, основная 9:00-19:00, вечер 19:00-23:50
    # (moex.com/n103379). ВРЕМЯ КЛИРИНГОВ по новому расписанию НЕ подтверждено - сверить на moex.com/s437;
    # до подтверждения окна клиринга/аукционов оставлены осторожными (в них не входим).
    phases = [
        (0,          6*60+50,     "pre_open",    "🔴 До открытия",             False, False, "Рынок ещё не открылся"),
        (6*60+50,    7*60,        "morning_auc", "🟡 Аукцион утр. открытия",   False, False, "Аукцион открытия - заявки не исполняются"),
        (7*60,       9*60,        "morning_pre", "🟠 Утренняя сессия",         True,  True,  "Низкая ликвидность, только топ-бумаги - вход с осторожностью"),
        (9*60,       9*60+10,     "opening_auc", "🟡 Открытие основной сессии", False, False, "Открытие основной сессии - не входим первые 10 минут"),
        (9*60+10,    13*60+45,    "morning",     "🟢 Основная сессия (утро)",  True,  True,  ""),
        (13*60+45,   14*60+5,     "clearing1",   "🔴 Клиринг 14:00",           False, False, "Клиринговый перерыв - не входим"),
        (14*60+5,    17*60+45,    "afternoon",   "🟢 Дневная сессия",          True,  True,  ""),
        (17*60+45,   18*60+40,    "closing",     "🟡 Закрытие основной",       True,  False, "Закрывай позиции"),
        (18*60+40,   19*60,       "clearing2",   "🔴 Аукцион закрытия",        False, False, "Аукцион закрытия - не входим"),
        (19*60,      19*60+5,     "eve_open",    "🟡 Открытие вечерней",       False, False, "Открытие вечерней - не входим"),
        (19*60+5,    23*60+45,    "evening",     "🟢 Вечерняя сессия",         True,  True,  ""),
        (23*60+45,   24*60,       "eod",         "🔴 Закрытие сессии",         False, False, "Закрывай всё до 23:50"),
    ]

    for start, end, phase, label, trade, enter, warning in phases:
        if start <= msk_time < end:
            # v39: по бэктесту (175 сделок) вход в первый час даёт ~70% всего убытка (-0.47% на сделку, PF 0.20).
            # Входы раньше entry_not_before_min (600 = 10:00) выключены; 0 = выключить это правило.
            try:
                nb = int(get_bot_settings().get("entry_not_before_min", 600) or 0)
            except Exception:
                nb = 0
            if enter and nb and msk_time < nb and msk_time >= 7 * 60:
                enter = False
                warning = f"До {nb // 60:02d}:{nb % 60:02d} новые входы выключены (настройка entry_not_before_min)"
            return {"phase": phase, "label": label, "trade": trade,
                    "enter": enter, "warning": warning,
                    "msk_time": f"{msk_hour:02d}:{msk_min:02d}"}

    return {"phase": "closed", "label": "🔴 Закрыто", "trade": False,
            "enter": False, "warning": ""}

def detect_candle_pattern(df: pd.DataFrame) -> str:
    if len(df) < 2:
        return "-"
    c, p = df.iloc[-1], df.iloc[-2]
    body = abs(c["close"] - c["open"])
    rng = c["high"] - c["low"]
    if rng == 0:
        return "Дожи"
    uw = c["high"] - max(c["close"], c["open"])
    lw = min(c["close"], c["open"]) - c["low"]
    if lw > body * 2 and uw < body * 0.5:
        return "📌 Пин-бар снизу"
    if uw > body * 2 and lw < body * 0.5:
        return "📌 Пин-бар сверху"
    if c["close"] > c["open"] and p["close"] < p["open"] and c["close"] > p["open"] and c["open"] < p["close"]:
        return "🟢 Бычье поглощение"
    if c["close"] < c["open"] and p["close"] > p["open"] and c["close"] < p["open"] and c["open"] > p["close"]:
        return "🔴 Медвежье поглощение"
    return "Обычная свеча"

def detect_market_regime(df: pd.DataFrame) -> dict:
    if len(df) < 40:
        return {"regime": "ranging", "label": "↔️ Боковик", "trend_mult": 1.0, "slope": 0}
    close = df["close"].values
    price = close[-1]
    ema20 = ta.ema(pd.Series(close), length=20).values
    ema50 = ta.ema(pd.Series(close), length=50).values
    ema20_v = ema20[~np.isnan(ema20)]
    ema50_v = ema50[~np.isnan(ema50)]
    if len(ema50_v) < 10:
        return {"regime": "ranging", "label": "↔️ Боковик", "trend_mult": 1.0, "slope": 0}
    slope = (ema50_v[-1] - ema50_v[-10]) / ema50_v[-10] * 100
    if price > ema20_v[-1] > ema50_v[-1] and slope > 0.1:
        return {"regime": "trending_up", "label": "📈 Восходящий тренд", "trend_mult": 1.2, "slope": slope}
    if price < ema20_v[-1] < ema50_v[-1] and slope < -0.1:
        return {"regime": "trending_down", "label": "📉 Нисходящий тренд", "trend_mult": 1.2, "slope": slope}
    return {"regime": "ranging", "label": "↔️ Боковик / Флэт", "trend_mult": 0.8, "slope": slope}

def find_support_resistance(df: pd.DataFrame, price: float, tf: str = "15m"):
    
    depth   = {"5m": 30, "15m": 30, "1h": 60, "4h": 150, "1d": 200}.get(tf, 30)
    n_side  = {"5m": 2,  "15m": 2,  "1h": 3,  "4h": 3,   "1d": 4  }.get(tf, 2)
    r = df.tail(depth).reset_index(drop=True)
    n = len(r)

    highs: dict[float, int] = {}  
    lows:  dict[float, int] = {}

    for i in range(n_side, n - n_side):
        h = float(r.iloc[i]["high"])
        l = float(r.iloc[i]["low"])

        if all(h >= float(r.iloc[i + k]["high"]) for k in range(-n_side, n_side + 1) if k != 0):
            
            touches = sum(
                1 for j in range(n)
                if abs(float(r.iloc[j]["high"]) - h) / h < 0.003
            )
            highs[h] = highs.get(h, 0) + touches

        if all(l <= float(r.iloc[i + k]["low"]) for k in range(-n_side, n_side + 1) if k != 0):
            touches = sum(
                1 for j in range(n)
                if abs(float(r.iloc[j]["low"]) - l) / l < 0.003
            )
            lows[l] = lows.get(l, 0) + touches

    def _cluster(levels: dict) -> list[float]:
        sorted_lvls = sorted(levels.keys())
        clustered = []
        skip = set()
        for i, lvl in enumerate(sorted_lvls):
            if lvl in skip:
                continue
            group = [l for l in sorted_lvls if abs(l - lvl) / max(lvl, 0.001) < 0.005]
            for g in group:
                skip.add(g)
            
            best = max(group, key=lambda x: levels.get(x, 0))
            clustered.append(best)
        return clustered

    all_highs = _cluster(highs)
    all_lows  = _cluster(lows)

    raw_supports    = sorted([l for l in all_lows  if l < price * 0.999], reverse=True)[:6]
    raw_resistances = sorted([h for h in all_highs if h > price * 1.001])[:6]

    flipped_to_resistance: list[float] = []
    flipped_to_support:    list[float] = []

    if len(r) >= 20:
        recent20    = r.tail(20)
        recent_high = float(recent20["high"].max())
        recent_low  = float(recent20["low"].min())

        for lvl in list(raw_supports):
            if recent_high > lvl > price:
                flipped_to_resistance.append(lvl)
                raw_supports.remove(lvl)

        for lvl in list(raw_resistances):
            if recent_low < lvl < price:
                flipped_to_support.append(lvl)
                raw_resistances.remove(lvl)

    supports    = sorted(flipped_to_support    + raw_supports,    key=lambda x: price - x)[:4]
    resistances = sorted(flipped_to_resistance + raw_resistances, key=lambda x: x - price)[:4]

    return supports, resistances

def calculate_sl_tp_stocks(signal: str, price: float, atr: float,
                           supports: list, resistances: list,
                           pd_levels: dict = None, tick_size: float = 0.0,
                           min_risk_pct: float = None, max_risk_pct: float = None) -> dict:
    if signal not in ("🟩 LONG", "🟥 SHORT/ВЫХОД"):
        return {}

    is_long   = "LONG" in signal
    _settings = get_bot_settings()
    
    min_tick  = tick_size if tick_size > 0 else (
        0.0001 if price < 0.01 else
        0.001  if price < 1   else
        0.01   if price < 50  else
        0.1    if price < 500 else
        1.0
    )
    _min_pct = _settings["sl_min_risk_pct"] if min_risk_pct is None else min_risk_pct      # v46: для фьючерсов свои пределы
    _max_pct = _settings["sl_max_risk_pct"] if max_risk_pct is None else max_risk_pct
    min_risk  = max(price * _min_pct / 100, min_tick * 2)
    max_risk  = price * _max_pct / 100
    atr_risk  = atr * 1.5

    all_supports    = list(supports or [])
    all_resistances = list(resistances or [])

    if pd_levels:
        for key in ("pdl", "pdm", "pdc", "pdh"):
            val = pd_levels.get(key, 0)
            if not val:
                continue
            if val < price * 0.999:
                all_supports.append(float(val))
            elif val > price * 1.001:
                all_resistances.append(float(val))

    _dec = max(4, 3 - int(math.floor(math.log10(max(price, 1e-9)))))      # v48: знаков после запятой по величине цены (0.005 -> 6)
    all_supports    = sorted(set(round(s, _dec) for s in all_supports if s > 0), reverse=True)
    all_resistances = sorted(set(round(r, _dec) for r in all_resistances if r > 0))

    def _round_price(p):
        
        if tick_size and tick_size > 0:
            return round(round(p / tick_size) * tick_size, 6)
        if price > 1000:  return round(p, 1)
        if price > 100:   return round(p, 2)
        if price > 10:    return round(p, 3)
        return round(p, _dec)

    if is_long:
        sl_level = None
        for sup in all_supports:
            dist = price - sup
            if min_risk <= dist <= max_risk:
                sl_level = sup
                break

        if sl_level:
            sl = _round_price(sl_level - sl_level * 0.001)
            sl_source = "за уровень поддержки"
        elif atr_risk <= max_risk:
            sl = _round_price(price - max(atr_risk, min_risk))
            sl_source = "ATR×1.5"
        else:
            sl = _round_price(price - min_risk)
            sl_source = "мин. риск"

        actual_risk = price - sl
        risk_pct    = actual_risk / price * 100

        if sl >= price or actual_risk < min_tick:
            sl          = _round_price(price - min_risk)
            actual_risk = price - sl
            risk_pct    = actual_risk / price * 100
            sl_source   = "мин. риск (скорректировано)"

        tp_candidates = [r for r in all_resistances if r > price + actual_risk * 0.5]

        if len(tp_candidates) >= 3:
            tp1 = _round_price(tp_candidates[0])
            tp2 = _round_price(tp_candidates[1])
            tp3 = _round_price(tp_candidates[2] if len(tp_candidates) > 2
                               else price + actual_risk * 4)
        elif len(tp_candidates) == 2:
            tp1 = _round_price(tp_candidates[0])
            tp2 = _round_price(tp_candidates[1])
            tp3 = _round_price(price + actual_risk * 4)
        elif len(tp_candidates) == 1:
            tp1 = _round_price(tp_candidates[0])
            tp2 = _round_price(price + actual_risk * 2.5)
            tp3 = _round_price(price + actual_risk * 4)
        else:
            # 🟢 Было risk×1.5 - по данным /outcome_stats средний MFE (лучшая
            # точка движения) по всем сигналам был всего +0.60%, а TP1×1.5
            # требовал минимум ~1.5% при минимальном риске 1% (часто больше,
            # если риск шире) - большинство сигналов физически не долетали
            # даже до TP1 и "протухали" за 4 часа (79% в статистике). Сузил
            # до ×1.2, ближе к реально наблюдаемому размаху движения.
            tp1 = _round_price(price + actual_risk * 1.2)
            tp2 = _round_price(price + actual_risk * 2.5)
            tp3 = _round_price(price + actual_risk * 4.0)

    else:
        sl_level = None
        for res in all_resistances:
            dist = res - price
            if min_risk <= dist <= max_risk:
                sl_level = res
                break

        if sl_level:
            sl = _round_price(sl_level + sl_level * 0.001)
            sl_source = "за уровень сопротивления"
        elif atr_risk <= max_risk:
            sl = _round_price(price + max(atr_risk, min_risk))
            sl_source = "ATR×1.5"
        else:
            sl = _round_price(price + min_risk)
            sl_source = "мин. риск"

        actual_risk = sl - price
        risk_pct    = actual_risk / price * 100

        if sl <= price or actual_risk < min_tick:
            sl          = _round_price(price + min_risk)
            actual_risk = sl - price
            risk_pct    = actual_risk / price * 100
            sl_source   = "мин. риск (скорректировано)"

        tp_candidates = [s for s in all_supports if s < price - actual_risk * 0.5]

        if len(tp_candidates) >= 3:
            tp1 = _round_price(tp_candidates[0])
            tp2 = _round_price(tp_candidates[1])
            tp3 = _round_price(tp_candidates[2] if len(tp_candidates) > 2
                               else price - actual_risk * 4)
        elif len(tp_candidates) == 2:
            tp1 = _round_price(tp_candidates[0])
            tp2 = _round_price(tp_candidates[1])
            tp3 = _round_price(price - actual_risk * 4)
        elif len(tp_candidates) == 1:
            tp1 = _round_price(tp_candidates[0])
            tp2 = _round_price(price - actual_risk * 2.5)
            tp3 = _round_price(price - actual_risk * 4)
        else:
            # 🟢 Симметрично LONG-ветке выше: risk×1.5 -> risk×1.2 по тем же
            # данным (средний MFE +0.60% против требуемых минимум ~1.5%).
            tp1 = _round_price(price - actual_risk * 1.2)
            tp2 = _round_price(price - actual_risk * 2.5)
            tp3 = _round_price(price - actual_risk * 4.0)

    # v46: порядок целей. При одном уровне S/R TP2 (=2.5R) мог оказаться БЛИЖЕ, чем TP1 (уровень дальше 2.5R); с узкими стопами фьючерсов это частый случай.
    _sg0 = 1 if is_long else -1
    _gap = actual_risk * 0.5
    if _sg0 * (tp2 - tp1) < _gap:
        tp2 = _round_price(tp1 + _sg0 * _gap)
    if _sg0 * (tp3 - tp2) < _gap:
        tp3 = _round_price(tp2 + _sg0 * _gap)

    # v40: геометрия выходов кратно стопу (по умолчанию выкл: 0 = уровни сопротивления/поддержки, как раньше).
    # Нужна, чтобы бэктест мог проверить «ближний» TP1 (например 0.8R) против дальнего - см. backtest_intraday.py --grid geometry.
    _r1 = float(_settings.get("tp1_r_mult", 0) or 0)
    if _r1 > 0:
        _r2 = float(_settings.get("tp2_r_mult", 0) or 0) or _r1 * 2.0
        _r3 = float(_settings.get("tp3_r_mult", 0) or 0) or _r1 * 3.5
        _risk = abs(price - sl)
        _sg = 1 if is_long else -1
        tp1 = _round_price(price + _sg * _risk * _r1)
        tp2 = _round_price(price + _sg * _risk * _r2)
        tp3 = _round_price(price + _sg * _risk * _r3)
        sl_source = f"{sl_source} · цели по R"

    rr = round(abs(tp2 - price) / max(abs(price - sl), 0.001), 2)

    warnings = []
    if rr < 1.5:
        warnings.append(f"⚠️ R/R низкий ({rr:.1f}) - рассмотри пропустить")
    if risk_pct > 2.5:
        warnings.append(f"⚠️ Большой риск {risk_pct:.1f}% - уменьши лот")

    return {
        "sl":        sl,
        "tp1":       tp1,
        "tp2":       tp2,
        "tp3":       tp3,
        "risk_pct":  round(risk_pct, 2),
        "rr_ratio":  rr,
        "sl_source": sl_source,
        "warn":      " | ".join(warnings),
    }

CANDLES_PER_TRADING_DAY_15M = 35  # ~8.75ч основной сессии MOEX / 15 мин - приблизительно, для нормировки

def calculate_volume_percentile(df_closed: pd.DataFrame, df_daily: pd.DataFrame = None) -> int:
    """
    Вычисляет относительный перцентиль объема (0-100%).
    Показывает, на сколько % текущий объем выше/ниже объемов за последние 30 дней.
    """
    try:
        # 🟢 isinstance вместо "is not None" - если asyncio.gather(...,
        # return_exceptions=True) вернул Exception вместо DataFrame,
        # len(Exception) упал бы TypeError'ом (уже был бы пойман try/except
        # ниже и не крашил бота, но лучше явно не путать ошибку с "нет данных").
        if isinstance(df_daily, pd.DataFrame) and len(df_daily) >= 15:
            # 🟢 РАНЬШЕ: cur_vol = объём ОДНОЙ 15-мин свечи × 4, сравнивался
            # с hist_vols = объём ЗА ВЕСЬ ДЕНЬ (~35 таких свечей). Час
            # (грубо) против дня целиком - структурно разные по масштабу
            # величины, поэтому объём почти всегда "не проходил" (0-20-й
            # перцентиль) даже в совершенно нормальные торговые дни - не
            # потому что объём был реально низким, а потому что сравнение
            # было некорректным само по себе. Теперь сравниваем ОДНУ свечу
            # с ТИПИЧНЫМ объёмом одной свечи в предыдущие дни (дневной
            # объём / кол-во свечей в сессии) - сопоставимые величины.
            hist_vols_per_candle = df_daily["volume"].dropna().values / CANDLES_PER_TRADING_DAY_15M
            cur_vol = float(df_closed["volume"].iloc[-1])
            percentile = (hist_vols_per_candle < cur_vol).mean() * 100
            return int(round(percentile))
        
        # Fallback по интрадей-свечам
        if len(df_closed) >= 20:
            hist_vols = df_closed["volume"].dropna().tail(100).values
            cur_vol   = float(df_closed["volume"].iloc[-1])
            percentile = (hist_vols < cur_vol).mean() * 100
            return int(round(percentile))
    except Exception as e:
        logger.debug(f"Volume percentile error: {e}")
    return 50 # Нейтральный перцентиль по умолчанию

# INSTRUMENT_PROFILES определён один раз в начале файла (здесь был дубль с теми же данными).

DEFAULT_TIER2_PROFILE = {"tier": 2, "min_trend": 60, "min_vol_percentile": 65, "news_weight": 1.0}
DEFAULT_TIER3_PROFILE = {"tier": 3, "min_trend": 55, "min_vol_percentile": 75, "news_weight": 0.8}
# 🟢 Раньше фьючерсы вообще не распознавались этой функцией и молча падали
# в DEFAULT_TIER3_PROFILE (самый мягкий порог по тренду среди всех профилей,
# 55) - независимо от того, Si это или нишевый контракт. Даём фьючерсам
# свой профиль, ближе к TIER2 у акций, а не автоматически самый слабый.
DEFAULT_FUTURES_PROFILE = {"tier": "fut", "min_trend": 60, "min_vol_percentile": 65, "news_weight": 1.0}

def get_instrument_profile(ticker: str) -> dict:
    """Возвращает правила и пороги для конкретной акции на основе её эшелона (Tier)."""
    tk = normalize_ticker(ticker)
    if tk in INSTRUMENT_PROFILES:
        return INSTRUMENT_PROFILES[tk]
    elif tk in FUTURES:
        return DEFAULT_FUTURES_PROFILE
    elif tk in LIQUID_TICKERS:
        return DEFAULT_TIER2_PROFILE
    else:
        return DEFAULT_TIER3_PROFILE
        
        
def _quick_direction(df_closed: pd.DataFrame) -> str | None:
    """Дешёвая проверка направления (те же условия VWAP/EMA, что в начале compute_tech_score).
    Нужна быстрому проходу сканера: тикеры без направления отсекаются по одной 15m-загрузке,
    без запросов старших ТФ/дневок."""
    try:
        row = df_closed.iloc[-1]
        close = float(row["close"])
        vwap  = float(row.get("vwap", 0) or 0)
        ema9  = float(row.get("ema9", 0) or 0)
        ema20 = float(row.get("ema20", 0) or 0)
        lg = sg = 0
        if vwap > 0:
            if close > vwap * 1.002:   lg += 1
            elif close < vwap * 0.998: sg += 1
        if ema9 > 0 and ema20 > 0:
            if close > ema9 > ema20:   lg += 1
            elif close < ema9 < ema20: sg += 1
        if lg > sg: return "long"
        if sg > lg: return "short"
    except Exception:
        pass
    return None


def entry_extension_metrics(df_closed: pd.DataFrame, direction: str, df_daily=None) -> dict:
    """Насколько движение УЖЕ прошло к моменту сигнала (в сторону сделки):
    ext_vwap / ext_ema20 - отрыв close от VWAP/EMA20 в ATR;
    range_atr - размер сигнальной свечи в ATR;
    daily_prog - % среднедневного хода, пройденного от дневного экстремума в сторону сигнала."""
    m = {"ext_vwap": None, "ext_ema20": None, "range_atr": None, "daily_prog": None}
    try:
        row = df_closed.iloc[-1]
        close = float(row["close"])
        atr = float(row.get("atr", 0) or 0)
        sign = 1.0 if direction == "long" else -1.0
        if atr > 0 and atr == atr:
            vwap  = float(row.get("vwap", 0) or 0)
            ema20 = float(row.get("ema20", 0) or 0)
            if vwap > 0:  m["ext_vwap"]  = sign * (close - vwap) / atr
            if ema20 > 0: m["ext_ema20"] = sign * (close - ema20) / atr
            m["range_atr"] = (float(row["high"]) - float(row["low"])) / atr
        if isinstance(df_daily, pd.DataFrame) and len(df_daily) >= 6:
            today = df_daily.iloc[-1]
            ok_today = True
            try:
                ts = pd.Timestamp(today["timestamp"])
                if ts.tzinfo is None:
                    ts = ts.tz_localize("UTC")
                ok_today = ts.tz_convert("Europe/Moscow").date() == msk_now().date()
            except Exception:
                pass
            if ok_today:
                prev = df_daily.iloc[:-1].tail(14)
                avg_rng = float((prev["high"] - prev["low"]).mean())
                if avg_rng > 0:
                    run = (close - float(today["low"])) if direction == "long" else (float(today["high"]) - close)
                    m["daily_prog"] = max(0.0, run / avg_rng * 100)
    except Exception as e:
        logger.debug(f"entry_extension_metrics: {e}")
    return m


def entry_extension_verdict(m: dict, mode_cfg: dict = None) -> tuple[bool, list]:
    """(растянуто?, причины). Пороги - в /settings, режим LOW/MID/HARD сдвигает лимит отрыва."""
    st = get_bot_settings()
    adj = float((mode_cfg or {}).get("ext_adj", 0) or 0)
    why = []
    lim = float(st.get("max_ext_atr", 0) or 0)
    if lim > 0:
        lim = max(0.5, lim + adj)
        for key, name in (("ext_vwap", "VWAP"), ("ext_ema20", "EMA20")):
            v = m.get(key)
            if v is not None and v > lim:
                why.append(f"цена уже {v:.1f} ATR от {name} (лимит {lim:.1f})")
    rl = float(st.get("max_candle_range_atr", 0) or 0)
    if rl > 0 and m.get("range_atr") is not None and m["range_atr"] > rl:
        why.append(f"сигнальная свеча {m['range_atr']:.1f} ATR (лимит {rl:.1f}) - импульс уже прошёл")
    dl = float(st.get("max_daily_atr_progress", 0) or 0)
    if dl > 0 and m.get("daily_prog") is not None and m["daily_prog"] > dl:
        why.append(f"пройдено {m['daily_prog']:.0f}% дневного хода (лимит {dl:.0f}%)")
    return bool(why), why


def pullback_entry_check(df_closed: pd.DataFrame, direction: str) -> tuple[bool, str]:
    """Вход на откате после импульса: цена вернулась к EMA9, тренд (EMA9/EMA20, VWAP) цел,
    последняя закрытая свеча - отскок в сторону сделки."""
    try:
        row = df_closed.iloc[-1]
        close, opn = float(row["close"]), float(row["open"])
        atr   = float(row.get("atr", 0) or 0)
        ema9  = float(row.get("ema9", 0) or 0)
        ema20 = float(row.get("ema20", 0) or 0)
        vwap  = float(row.get("vwap", 0) or 0)
        if not (atr > 0 and ema9 > 0 and ema20 > 0):
            return False, "нет данных для проверки отката"
        if direction == "long":
            if not ema9 > ema20:                 return False, "тренд сломан (EMA9 ниже EMA20)"
            if close < ema20 - 0.2 * atr:        return False, "откат слишком глубокий (ниже EMA20)"
            if vwap > 0 and close < vwap * 0.999: return False, "цена ушла ниже VWAP"
            if close > ema9 + 0.35 * atr:        return False, "откат ещё не случился (цена выше EMA9)"
            if not close > opn:                  return False, "нет отскока (свеча не зелёная)"
        else:
            if not ema9 < ema20:                 return False, "тренд сломан (EMA9 выше EMA20)"
            if close > ema20 + 0.2 * atr:        return False, "откат слишком глубокий (выше EMA20)"
            if vwap > 0 and close > vwap * 1.001: return False, "цена ушла выше VWAP"
            if close < ema9 - 0.35 * atr:        return False, "откат ещё не случился (цена ниже EMA9)"
            if not close < opn:                  return False, "нет отскока (свеча не красная)"
        return True, "вход на откате к EMA9, отскок подтверждён"
    except Exception as e:
        return False, f"ошибка проверки отката: {e}"


def compute_tech_score(df: pd.DataFrame, mode_cfg: dict,
                       imoex_regime: dict = None,
                       htf_trend: dict = None, pd_levels: dict = None,
                       macd_div: str = "", df_daily: pd.DataFrame = None,
                       force_direction: str | None = None,
                       rvol: dict | None = None) -> tuple[str, int, list, dict]:
    """
    ГЕЙТОВАЯ СИСТЕМА MOEX. Сигнал выдаётся ТОЛЬКО если проходят ВСЕ гейты:
    trend / volume / execution / freshness (v35: не входить, когда движение уже прошло).
    force_direction - режим «вход на откате»: объём импульса уже подтверждён раньше,
    вместо volume/freshness проверяется сам откат (pullback_entry_check).
    """
    row = df.iloc[-1]
    close = float(row["close"])
    vol_r = _safe_vol_ratio(row.get("vol_ratio"))
    vwap  = float(row.get("vwap", 0) or 0)
    vwap_dev = float(row.get("vwap_dev", 0) or 0)
    ema9  = float(row.get("ema9", 0) or 0)
    ema20 = float(row.get("ema20", 0) or 0)
    has_vwap = vwap > 0

    long_gates, short_gates = 0, 0
    reasons = []

    if has_vwap:
        if close > vwap * 1.002:
            long_gates += 1; reasons.append(f"Выше VWAP (+{vwap_dev:.2f}%)")
        elif close < vwap * 0.998:
            short_gates += 1; reasons.append(f"Ниже VWAP ({vwap_dev:.2f}%)")

    if ema9 > 0 and ema20 > 0:
        if close > ema9 > ema20:
            long_gates += 1; reasons.append("EMA9 > EMA20")
        elif close < ema9 < ema20:
            short_gates += 1; reasons.append("EMA9 < EMA20")

    pullback_mode = force_direction in ("long", "short")
    if pullback_mode:
        direction = force_direction
    elif long_gates > short_gates:
        direction = "long"
    elif short_gates > long_gates:
        direction = "short"
    else:
        return "НЕТ СИГНАЛА", 0, ["Нет чёткого трендового направления"], {}

    # 🚪 GATE 1: TREND SCORE
    trend_score = 50
    if direction == "long" and close > vwap: trend_score += 15
    if direction == "short" and close < vwap: trend_score += 15
    if macd_div and (("Бычья" in macd_div) if direction == "long" else ("Медвежья" in macd_div)):
        trend_score += 25; reasons.append("🔥 " + macd_div)
    if htf_trend and htf_trend.get("trend") == ("bull" if direction == "long" else "bear"):
        trend_score += 15

    # 🚪 GATE 2: VOLUME SCORE (Percentile)
    vol_percentile = calculate_volume_percentile(df, df_daily)
    volume_score   = vol_percentile
    rvol_eff = rvol.get("eff") if (rvol and not pullback_mode) else None
    if pullback_mode:
        volume_score = max(vol_percentile, 70)
        reasons.append("↩️ Откат после импульса: объём импульса уже подтверждён")
    elif rvol_eff is not None:
        # v37: объём сравниваем с ОБЫЧНЫМ для этого времени суток (открытие/обед/вечерка живут по-разному)
        volume_score = max(vol_percentile, min(100, int(40 + 25 * rvol_eff)))
        reasons.append(f"Объём: RVOL к этому времени суток x{rvol_eff:.1f} (свеча x{rvol['bar']:.1f}, час x{rvol['hour']:.1f}); перцентиль 30d {vol_percentile}")
    else:
        reasons.append(f"Объём: {vol_percentile}-й перцентиль за 30d (x{vol_r:.1f})")

    # 🚪 GATE 3: EXECUTION SCORE
    # v35: раньше 75 - 25 = 50 при пороге 50 -> «поздний вход» не блокировал НИЧЕГО.
    # Теперь штраф -35: свеча, закрытая у экстремума (>=80% диапазона), не проходит в MID/LOW.
    exec_score = 75
    pullback_ok = True
    if pullback_mode:
        pullback_ok, pb_reason = pullback_entry_check(df, direction)
        reasons.append(("✅ " if pullback_ok else "⏳ ") + pb_reason)
        if not pullback_ok:
            exec_score = 40
    else:
        try:
            last_high = float(df["high"].iloc[-1])
            last_low  = float(df["low"].iloc[-1])
            c_rng = last_high - last_low
            if c_rng > 0:
                c_prog = (close - last_low) / c_rng * 100 if direction == "long" else (last_high - close) / c_rng * 100
                if c_prog >= 80:
                    exec_score -= 35
                    reasons.append(f"⚠️ Свеча закрыта у экстремума ({c_prog:.0f}% диапазона)")
        except Exception:
            pass

    # 🚪 GATE 4: FRESHNESS - сколько движения уже прошло к моменту сигнала
    gate_fresh_pass = True
    ext_reasons: list = []
    ext_m: dict = {}
    if not pullback_mode:
        ext_m = entry_extension_metrics(df, direction, df_daily)
        extended, ext_reasons = entry_extension_verdict(ext_m, mode_cfg)
        gate_fresh_pass = not extended
        if extended:
            reasons.append("⏳ Вход поздний: " + "; ".join(ext_reasons))

    now_hour = msk_now().hour
    is_morning = 7 <= now_hour < 9

    profile = get_instrument_profile(df.attrs.get("ticker", ""))

    mode_cfg = mode_cfg or {}
    min_trend = profile["min_trend"] + mode_cfg.get("trend_adj", 0)
    min_trend = max(30, min(90, min_trend))

    min_vol_p = max(35, profile["min_vol_percentile"] - (15 if is_morning else 0))
    min_vol_p = min_vol_p + mode_cfg.get("vol_percentile_adj", 0)
    min_vol_p = max(20, min(90, min_vol_p))

    exec_min = 50 + mode_cfg.get("exec_min_adj", 0)
    exec_min = max(20, min(80, exec_min))

    gate_trend_pass  = trend_score >= min_trend
    rvol_min = max(0.8, float(get_bot_settings().get("rvol_min", 1.5) or 0) + float(mode_cfg.get("rvol_adj", 0) or 0))
    if pullback_mode:
        gate_volume_pass = True
    elif rvol_eff is not None:
        gate_volume_pass = rvol_eff >= rvol_min
    else:
        gate_volume_pass = vol_percentile >= min_vol_p
    gate_exec_pass   = exec_score >= exec_min

    gates_summary = {
        "tier": profile["tier"], "direction": direction,
        "trend_score": trend_score, "gate_trend": gate_trend_pass, "min_trend": min_trend,
        "vol_percentile": vol_percentile, "gate_vol": gate_volume_pass, "min_vol_p": min_vol_p,
        "rvol": None if rvol_eff is None else round(rvol_eff, 2), "rvol_min": round(rvol_min, 2),
        "exec_score": exec_score, "gate_exec": gate_exec_pass, "exec_min": exec_min,
        "gate_fresh": gate_fresh_pass, "pullback_mode": pullback_mode,
        "ext_vwap": None if ext_m.get("ext_vwap") is None else round(ext_m["ext_vwap"], 2),
        "ext_ema20": None if ext_m.get("ext_ema20") is None else round(ext_m["ext_ema20"], 2),
        "range_atr": None if ext_m.get("range_atr") is None else round(ext_m["range_atr"], 2),
        "daily_prog": None if ext_m.get("daily_prog") is None else round(ext_m["daily_prog"], 1),
    }

    if gate_trend_pass and gate_volume_pass and gate_exec_pass and gate_fresh_pass:
        signal = "🟩 LONG" if direction == "long" else "🟥 SHORT/ВЫХОД"
    else:
        signal = "НЕТ СИГНАЛА"
        # Тренд и объём в порядке, но поздно (растянуто / свеча у экстремума) -> кандидат на
        # «вход на откате». Сканер поставит его под наблюдение вместо входа в догонку.
        if (not pullback_mode and gate_trend_pass and gate_volume_pass
                and (not gate_fresh_pass or not gate_exec_pass)):
            gates_summary["pullback_candidate"] = True

    total_score = int(round((trend_score + volume_score + exec_score) / 3))
    return signal, total_score, reasons, gates_summary


def calculate_daily_poc(df_daily) -> float | None:
    """
    Считает HVN (High Volume Node) - ценовой уровень с наибольшим объёмом.
    Использует high/low/volume каждой свечи: объём распределяется равномерно
    между low и high, строится гистограмма по 30 бинам.
    Честнее чем по close-ценам, но не настоящий TPO (нет тиковых данных).
    Результат отображается как 'HVN' а не 'POC'.
    """
    if df_daily is None or not isinstance(df_daily, pd.DataFrame) or len(df_daily) < 10:
        return None
    try:
        highs   = df_daily["high"].values.astype(float)
        lows    = df_daily["low"].values.astype(float)
        volumes = df_daily["volume"].values.astype(float)

        min_p = float(lows.min())
        max_p = float(highs.max())
        if min_p >= max_p:
            return float((min_p + max_p) / 2)

        n_bins  = 30
        bins    = np.linspace(min_p, max_p, n_bins + 1)
        bin_vol = np.zeros(n_bins)

        for hi, lo, vol in zip(highs, lows, volumes):
            if hi <= lo or vol <= 0:
                continue
            
            candle_range = hi - lo
            for j in range(n_bins):
                overlap = min(hi, bins[j + 1]) - max(lo, bins[j])
                if overlap > 0:
                    bin_vol[j] += vol * overlap / candle_range

        max_idx = int(np.argmax(bin_vol))
        hvn = (bins[max_idx] + bins[max_idx + 1]) / 2
        return float(hvn)
    except Exception:
        return None

# === СЫРЬЕВЫЕ ПОВОДЫРИ ДЛЯ АКЦИЙ MOEX ===
COMMODITY_DRIVERS = {
    "PLZL":  ("GDU6", "Золото (Gold)"),
    "POLY":  ("GDU6", "Золото (Gold)"),
    "LKOH":  ("BRU6", "Нефть Brent"),
    "ROSN":  ("BRU6", "Нефть Brent"),
    "TATN":  ("BRU6", "Нефть Brent"),
    "TATNP": ("BRU6", "Нефть Brent"),
    "NVTK":  ("NGU6", "Природный газ"),
    "GAZP":  ("NGU6", "Природный газ"),
    "SBER":  ("SiU6", "Доллар/Рубль"),
    "SBERP": ("SiU6", "Доллар/Рубль"),
    "SNGS":  ("SiU6", "Доллар/Рубль"),
    "SNGSP": ("SiU6", "Доллар/Рубль"),
}

def index_stock_moves(df_idx, df_stock, window_min: int = 60, idx_bar_min: int = 10, now=None, max_age_min: int = 90):
    """Движение индекса и акции за ОДНО И ТО ЖЕ окно по времени. Индекс с ISS идёт с задержкой 15 минут, поэтому окно задаёт
    ПОСЛЕДНИЙ бар индекса, а цену акции берём на те же моменты по её 5-минуткам. (Раньше: индекс - 5 десятиминуток назад,
    акция - 4 пятнадцатиминутки назад, и концы окон не совпадали.) Возвращает (индекс %, акция %, конец окна) или None."""
    try:
        ti = pd.to_datetime(df_idx["timestamp"])
        ti = ti.dt.tz_localize("Europe/Moscow") if ti.dt.tz is None else ti.dt.tz_convert("Europe/Moscow")
        ends = (ti + pd.Timedelta(minutes=idx_bar_min)).dt.tz_convert("UTC")
        t_end = ends.iloc[-1]
        now = now if now is not None else pd.Timestamp.now(tz="UTC")
        if (now - t_end) > pd.Timedelta(minutes=max_age_min):
            return None                                           # индекс устарел (до открытия / ISS не отвечает)
        t_start = t_end - pd.Timedelta(minutes=window_min)
        past = ends <= t_start
        if not past.any():
            return None
        idx_now, idx_past = float(df_idx["close"].iloc[-1]), float(df_idx["close"][past.values].iloc[-1])
        st_ends = pd.to_datetime(df_stock["timestamp"], utc=True) + pd.Timedelta(minutes=5)

        def at(t):
            m = st_ends <= t
            return float(df_stock["close"][m.values].iloc[-1]) if m.any() else None
        s_now, s_past = at(t_end), at(t_start)
        if s_now is None or s_past is None or idx_past <= 0 or s_past <= 0:
            return None
        return (idx_now / idx_past - 1) * 100, (s_now / s_past - 1) * 100, t_end
    except Exception:
        return None

async def check_index_participation_alignment(ticker: str, tech_signal: str) -> tuple[bool, str]:
    """
    ФИЛЬТР ОТСТАВАНИЯ ОТ ИНДЕКСА (Index Participation):
    Если IMOEX растет (>+0.3%), а наша акция падает/не растет (<=0.0%) — ЛОНГ заблокирован!
    (В бумаге идет скрытая разгрузка крупного игрока).
    """
    tk = normalize_ticker(ticker)
    profile = get_instrument_profile(tk)
    if profile["tier"] > 2:
        return False, "" # 3-й эшелон живет своей жизнью, фильтр только для 1-2 эшелона

    is_long  = "LONG" in tech_signal
    is_short = "SHORT" in tech_signal or "ВЫХОД" in tech_signal
    if not (is_long or is_short):
        return False, ""

    try:
        # Динамика РЕАЛЬНОГО индекса IMOEX (не акции биржи MOEX) за ~1 час
        df_moex = await fetch_imoex_index_candles(days=2, interval=10)
        if df_moex is None or len(df_moex) < 8:
            return False, ""
        figi_stock = MOEX_STOCKS.get(tk, (None,))[0]
        if not figi_stock:
            return False, ""
        df_stock = await fetch_candles_tinkoff(figi_stock, "CANDLE_INTERVAL_5_MIN", 80)
        if df_stock is None or len(df_stock) < 20:
            return False, ""
        mv = index_stock_moves(df_moex, df_stock)
        if mv is None:
            return False, ""
        moex_move_pct, stock_move_pct, _t_end = mv

        # ЛОГИКА 1: IMOEX растет (>=+0.3%), а акция падает/застряла (<=0.0%) -> Скрытая разгрузка!
        if is_long and moex_move_pct >= 0.3 and stock_move_pct <= 0.0:
            return True, f"Индекс IMOEX растет ({moex_move_pct:+.2f}%), но {tk} отстает ({stock_move_pct:+.2f}%) — В бумаге идет разгрузка!"

        # ЛОГИКА 2: IMOEX падает (<=-0.3%), а акция упирается/растет (>=+0.1%) -> Шорт опасен
        if is_short and moex_move_pct <= -0.3 and stock_move_pct >= 0.1:
            return True, f"Индекс IMOEX падает ({moex_move_pct:+.2f}%), но {tk} упирается ({stock_move_pct:+.2f}%) — Локальная сила акции!"

    except Exception as e:
        logger.debug(f"Index participation check error {ticker}: {e}")

    return False, ""

def _quick_no_signal(ticker: str, name: str, sector: str, tf: str, df_closed: pd.DataFrame) -> dict:
    """Минимальный результат для тикера без направления (быстрый проход сканера: без запросов
    старших ТФ/дневок/IMOEX). Поля - те, что читают _run_scan и экспорт лога."""
    price = float(df_closed["close"].iloc[-1])
    try:
        atr = float(df_closed["atr"].dropna().iloc[-1])
    except Exception:
        atr = price * 0.01
    try:
        tier, warn = get_liquidity_tier(ticker, df_closed)
    except Exception:
        tier, warn = "medium", ""
    res = {
        "ticker": ticker, "name": name, "sector": sector, "tf": tf,
        "price": price, "atr": round(atr, 2), "atr_raw": atr,
        "atr_pct": round(atr / price * 100, 2) if price else 0,
        "tech_signal": "НЕТ СИГНАЛА", "tech_score": 0,
        "tech_reasons": ["Нет чёткого трендового направления"],
        "regime": {}, "imoex_regime": {}, "htf_trend": {}, "pd_levels": {},
        "pd_level_name": "", "pd_level_dist": 0.0, "macd_div": "", "session": get_session_phase(),
        "news_items": [], "news_ai": {"confirmed": "НЕТ СИГНАЛА", "filter_status": "PENDING",
                                      "ai_skip_reason": "deferred", "event_type": "", "event_weight": 0, "summary": ""},
        "final_signal": "НЕТ СИГНАЛА", "sl_tp": {}, "supports": [], "resistances": [], "candle": "",
        "vol_ratio": 0, "time_warning": "", "calendar": {}, "dividend": {}, "sector_modifier": {},
        "driver_warn": "", "index_warn": "", "liquidity_tier": tier, "liquidity_warn": warn,
        "candle_progress_pct": 0.0, "candle_progress_note": "",
        "daily_atr_progress_pct": 0.0, "daily_atr_progress_note": "",
        "price_anomaly": None, "edisclosure_items": [], "mtf_trends": {}, "daily_poc": None,
        "gates_summary": {},
    }
    try:
        _rpush_log(RK_SIGNAL_LOG, {
            "ts": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "ticker": ticker, "tf": tf, "price": price,
            "tech_signal": "НЕТ СИГНАЛА", "tech_score": 0, "final_signal": "НЕТ СИГНАЛА",
            "filter_status": "PENDING", "event_type": "", "event_weight": 0, "ai_summary": "",
            "ai_skip_reason": "no_direction", "macd_div": "", "htf_trend": {}, "imoex_regime": "",
            "candle_progress_pct": 0.0, "daily_atr_progress_pct": 0.0,
        }, max_len=5000)
    except Exception:
        pass
    return res


async def analyze_stock(ticker: str, tf: str = DEFAULT_TF, mode_cfg: dict = None, run_ai: bool = True,
                        pullback_dir: str | None = None) -> dict | None:
    if mode_cfg is None:
        mode_cfg = TRADE_MODES[get_scan_mode()]
    ticker = ticker.upper()
    if ticker not in MOEX_STOCKS:
        return {"error": f"Тикер {ticker} не найден в списке MOEX_STOCKS."}

    _, name, sector, *_ = MOEX_STOCKS[ticker]

    news_items = []
    imoex_regime = {"regime": "neutral", "label": "⚪ IMOEX: тренд неопределен"}
    htf_trend = {"trend": "neutral", "label": "❓ HTF неизвестен", "htf": "1h"}
    cal_check = {"block": False, "warning": "", "events": [], "score_penalty": 0}

    try:
        df_result, meta = await fetch_stock_data(ticker, tf)
    except Exception as e:
        return {"error": f"Ошибка загрузки котировок {ticker}: {e}"}

    if df_result is None or len(df_result) < 20:
        try:
            interval, _, limit = TF_MAP.get(tf, TF_MAP[DEFAULT_TF])
            figi_fb = MOEX_STOCKS[ticker][0]
            df_fb = await fetch_candles_tinkoff(figi_fb, interval, limit * 2)
            if df_fb is not None and len(df_fb) >= 20:
                df_result = df_fb
            else:
                try:
                    df_moex = await fetch_candles_moex(ticker, interval, limit)
                    if df_moex is not None and len(df_moex) >= 20:
                        df_result = df_moex
                    else:
                        return {"error": f"Недостаточно данных ({ticker}, TF={tf})."}
                except Exception as moex_err:
                    return {"error": f"Недостаточно данных ({ticker}, TF={tf}): {moex_err}"}
        except Exception as fb_err:
            return {"error": f"Недостаточно данных ({ticker}, TF={tf}): {fb_err}"}

    figi = MOEX_STOCKS[ticker][0]

    # 🟢 v35: БЫСТРЫЙ ПРОХОД. Раньше каждый тикер (даже без направления - это ~86% скана)
    # тянул 6-7 запросов, скан 64 тикеров шёл 3-5 минут и сигнал приходил с большим опозданием.
    # Теперь без направления тикер отсекается по одной 15m-загрузке.
    _pre_df = None
    _tf_min = TF_MAP.get(tf, TF_MAP[DEFAULT_TF])[1]
    if not run_ai and not pullback_dir:
        try:
            _pre_df = calculate_indicators(df_result, tf)
            _pre_closed = _drop_forming_candle(_pre_df, _tf_min)
            if _quick_direction(_pre_closed) is None:
                return _quick_no_signal(ticker, name, sector, tf, _pre_closed)
        except Exception as _qe:
            logger.debug(f"quick precheck {ticker}: {_qe}")
            _pre_df = None

    _need_mtf = run_ai or bool(pullback_dir)
    df_daily_task = fetch_daily_candles(ticker, figi)
    if _need_mtf:
        t_15m, t_1h, t_4h, df_daily_res = await asyncio.gather(
            get_tf_trend_state(ticker, figi, "15m"),
            get_tf_trend_state(ticker, figi, "1h"),
            get_tf_trend_state(ticker, figi, "4h"),
            df_daily_task,
            return_exceptions=True
        )
    else:
        # MTF-метки нужны только для карточки сигнала - дотянем их ниже, и только кандидатам
        t_15m = t_1h = t_4h = "неизвестно"
        try:
            df_daily_res = await df_daily_task
        except Exception as _de:
            df_daily_res = _de

    mtf_trends = {
        "15m": t_15m if not isinstance(t_15m, Exception) else "неизвестно",
        "1h":  t_1h  if not isinstance(t_1h,  Exception) else "неизвестно",
        "4h":  t_4h  if not isinstance(t_4h,  Exception) else "неизвестно",
    }
    daily_poc = calculate_daily_poc(df_daily_res) if (df_daily_res is not None and not isinstance(df_daily_res, Exception)) else None

    try:
        imoex_task = fetch_imoex_regime()
        htf_task   = get_htf_trend(ticker, figi, tf)

        # 🟢 Раньше сбор новостей (RSS по компании/сектору/сырью/макро,
        # 4 конкурентных сетевых запроса каждый по ~20 источникам) выполнялся
        # БЕЗУСЛОВНО, даже при run_ai=False - хотя единственный потребитель
        # news_items дальше по коду находится ВНУТРИ if run_ai: (сам вызов
        # ai_evaluate_news). То есть "быстрый чисто технический" проход
        # _run_scan (используется автосканером на ВСЁМ вотчлисте каждые
        # 10 минут) на деле тянул полный новостной фон по каждому тикеру и
        # тут же его выбрасывал - именно то, что run_ai=False должен был
        # исключить по своему собственному комментарию в коде. Новости
        # нужны только когда мы реально зовём ИИ, поэтому убираем их из
        # быстрого прохода - для тикеров, ставших сигналом, их всё равно
        # дотянет _evaluate_and_edit_signal (там уже есть свой fallback
        # "если news_items пустые - дособрать").
        if run_ai:
            news_task        = fetch_russian_news(ticker, sector)
            commodity_task   = fetch_commodity_news(sector)
            sector_news_task = fetch_sector_news(sector)
            macro_task       = fetch_macro_news()

            news_res, commodity_res, sector_news_res, macro_res, imoex_res, htf_res = await asyncio.gather(
                news_task, commodity_task, sector_news_task, macro_task, imoex_task, htf_task,
                return_exceptions=True
            )

            if not isinstance(news_res, Exception) and news_res is not None:
                _settings = get_bot_settings()
                max_age = (_settings["news_max_age_liquid_min"] if ticker in LIQUID_TICKERS else _settings["news_max_age_min"])
                news_items = [it for it in news_res if it.get("age_min", 0) <= max_age]
            if not isinstance(commodity_res, Exception) and commodity_res:
                news_items = news_items + commodity_res
            if not isinstance(sector_news_res, Exception) and sector_news_res:
                news_items = news_items + sector_news_res
            if not isinstance(macro_res, Exception) and macro_res:
                news_items = news_items + macro_res

            # 🟢 Подмешиваем ещё активные факты по компании (дивиденды/байбек/
            # допэмиссия/санкции), которые уже выпали из короткого окна свежести
            # RSS, но по своему типу событий должны ещё учитываться (см.
            # EVENT_DURATION_DAYS). Без этого допэмиссия недели назад просто
            # исчезала бы из анализа через 10-120 минут как обычная новость.
            try:
                sustained_facts = _load_ticker_facts(ticker)
                if sustained_facts:
                    news_items = news_items + sustained_facts
            except Exception as sf_err:
                logger.debug(f"_load_ticker_facts {ticker}: {sf_err}")
        else:
            imoex_res, htf_res = await asyncio.gather(imoex_task, htf_task, return_exceptions=True)

        if not isinstance(imoex_res, Exception) and imoex_res is not None:
            imoex_regime = imoex_res
        if not isinstance(htf_res, Exception) and htf_res is not None:
            htf_trend = htf_res
    except Exception as aux_err:
        logger.warning(f"Ошибка сбора данных для {ticker}: {aux_err}")

    df = _pre_df if _pre_df is not None else calculate_indicators(df_result, tf)
    df_closed = _drop_forming_candle(df, _tf_min)
    price = float(df_closed["close"].iloc[-1])
    atr   = float(df_closed["atr"].dropna().iloc[-1]) if "atr" in df_closed.columns else price * 0.01
    regime  = detect_market_regime(df_closed)
    supports, resistances = find_support_resistance(df_closed, price, tf)
    liquidity_tier, liquidity_warn = get_liquidity_tier(ticker, df_closed)
    
    effective_mode = dict(mode_cfg)
    pd_levels  = get_previous_day_levels(df_closed)
    pd_level_name, pd_level_dist = get_pd_level_context(pd_levels, price)
    macd_div   = detect_macd_divergence(df_closed)
    session    = get_session_phase()

    # 🟢 2.3: Прописываем тикер в свойства DataFrame и вызываем новый скоринг с профилями
    df_closed.attrs["ticker"] = ticker
    _rvol = None if pullback_dir else rvol_for(ticker, df_closed)
    tech_signal, tech_score, tech_reasons, gates_summary = compute_tech_score(
        df_closed, effective_mode, imoex_regime=imoex_regime,
        htf_trend=htf_trend, pd_levels=pd_levels, macd_div=macd_div, df_daily=df_daily_res,
        force_direction=pullback_dir, rvol=_rvol
)

    price_anomaly = detect_price_anomaly(df_closed, tf)
    edisclosure_items: list = []

    # MTF-метки для карточки - только тем, кто стал кандидатом на сигнал (быстрый проход)
    if not _need_mtf and ("LONG" in tech_signal or "SHORT" in tech_signal):
        _mt = await asyncio.gather(
            get_tf_trend_state(ticker, figi, "15m"),
            get_tf_trend_state(ticker, figi, "1h"),
            get_tf_trend_state(ticker, figi, "4h"),
            return_exceptions=True
        )
        mtf_trends = {k: (v if not isinstance(v, Exception) else "неизвестно")
                      for k, v in zip(("15m", "1h", "4h"), _mt)}

    # ── v37: катализатор и жизнеспособность. ДО календаря/ИИ: всё дальнейшее считается от обновлённого сигнала ──
    cut_reason, catalyst = "", None
    _st37 = get_bot_settings()
    _dir37 = (gates_summary or {}).get("direction")
    _directional = ("LONG" in tech_signal or "SHORT" in tech_signal)
    if _dir37 and not pullback_dir and (_directional or (gates_summary or {}).get("pullback_candidate")):
        try:
            catalyst = evaluate_catalyst(ticker, sector, _dir37, price, atr, df_closed, df_daily_res, _rvol, imoex_regime, _st37)
            _ok_c, _cut_c, _txt_c = catalyst_gate(catalyst, _st37)
            tech_reasons = list(tech_reasons) + [_txt_c]
            if not _ok_c:
                cut_reason = _cut_c
                if _directional:
                    tech_signal, _directional = "НЕТ СИГНАЛА", False
                gates_summary.pop("pullback_candidate", None)
        except Exception as _ce:
            logger.debug(f"catalyst {ticker}: {_ce}")
    if _directional:
        try:
            _pre_sl_tp = calculate_sl_tp_stocks(tech_signal, price, atr, supports, resistances, pd_levels=pd_levels)
            _ok_v, _why_v = viability_check(tech_signal, price, atr, _pre_sl_tp, df_daily_res, _st37)
            if not _ok_v:
                tech_reasons = list(tech_reasons) + ["📉 Мало хода: " + "; ".join(_why_v)]
                tech_signal, cut_reason = "НЕТ СИГНАЛА", (cut_reason or "viability")
                gates_summary.pop("pullback_candidate", None)
        except Exception as _ve:
            logger.debug(f"viability {ticker}: {_ve}")

    # 🟢 Считаем календарь/дивиденды ДО вызова ИИ (раньше считались после -
    # и в промпт вообще не попадали, ИИ никогда не видел ни ЦБ, ни отсечек).
    cal_check = check_calendar_block(ticker)
    div_check = check_dividend_cutoff(ticker)

    # Штраф за близкие события календаря (5/15/25) раньше считался, но никуда не
    # применялся. Режем score только у направленных сигналов и ДО вызова ИИ,
    # чтобы is_tech_too_weak и порог min_tech_score_confirmed его учитывали.
    _cal_pen = int(cal_check.get("score_penalty", 0) or 0)
    if _cal_pen > 0 and ("LONG" in tech_signal or "SHORT" in tech_signal):
        tech_score = max(0, tech_score - _cal_pen)
        tech_reasons = list(tech_reasons) + [f"📅 Штраф за событие календаря: -{_cal_pen} к score"]

    if run_ai:
        try:
            news_ai = await ai_evaluate_news(
                news_items, ticker, sector, tech_signal, tech_score,
                price_anomaly=price_anomaly, edisclosure_items=edisclosure_items, htf_trend=htf_trend,
                cal_check=cal_check, div_check=div_check,
            )
        except Exception:
            news_ai = {"confirmed": tech_signal, "filter_status": "CONFIRMED", "event_type": "", "event_weight": 0, "summary": ""}
    else:
        news_ai = {"confirmed": tech_signal, "ai_skip_reason": "deferred", "filter_status": "PENDING", "event_type": "", "event_weight": 0, "summary": ""}

    final_signal = news_ai.get("confirmed", tech_signal)

    if imoex_regime and imoex_regime.get("regime") == "bear" and "LONG" in final_signal:
        final_signal = f"⚠️ {final_signal} (IMOEX медвежий)"

    if not session["enter"] and ("LONG" in final_signal or "SHORT" in final_signal):
        phase_warn = session.get("warning", "")
        final_signal = f"⏸ {final_signal} ({phase_warn or session['label']})"

    # 1. Проверка геополитического модификатора сектора
    try:
        sector_check = check_signal_against_sector_modifier(sector, final_signal)
    except Exception as sm_err:
        logger.debug(f"check_signal_against_sector_modifier {ticker}: {sm_err}")
        sector_check = {"conflict": False, "warning_ru": ""}

    if sector_check.get("conflict") and "CONFIRMED" in final_signal:
        final_signal = final_signal.replace("CONFIRMED", "WEAK ⚠️ (геополитика)")

    # 2. Проверка сырьевого поводыря (Gold, Brent, Gas, USD/RUB)
    try:
        driver_conflict, driver_warn = await check_commodity_driver_alignment(ticker, final_signal)
    except Exception as drv_err:
        logger.debug(f"Commodity driver check error {ticker}: {drv_err}")
        driver_conflict, driver_warn = False, ""

    if driver_conflict:
        if "CONFIRMED" in final_signal:
            final_signal = final_signal.replace("CONFIRMED", "WEAK ⚠️ (сырьё)")
        elif "LONG" in final_signal or "SHORT" in final_signal:
            tech_score = max(0, tech_score - 15)

    # 3. Проверка фильтра отставания от Индекса MOEX
    try:
        index_part_conflict, index_part_warn = await check_index_participation_alignment(ticker, final_signal)
    except Exception as idx_err:
        logger.debug(f"Index participation check error {ticker}: {idx_err}")
        index_part_conflict, index_part_warn = False, ""

    if index_part_conflict:
        if "CONFIRMED" in final_signal:
            final_signal = final_signal.replace("CONFIRMED", "WEAK ⚠️ (индекс)")
        elif "LONG" in final_signal or "SHORT" in final_signal:
            tech_score = max(0, tech_score - 15)

    sl_tp = calculate_sl_tp_stocks(tech_signal, price, atr, supports, resistances, pd_levels=pd_levels)
    
    # 🟢 ВОССТАНОВЛЕН РАСЧЕТ ПРОГРЕССА СВЕЧИ
    candle_progress_pct  = 0.0
    candle_progress_note = ""
    try:
        last_open  = float(df_closed["open"].iloc[-1])
        last_high  = float(df_closed["high"].iloc[-1])
        last_low   = float(df_closed["low"].iloc[-1])
        candle_range = last_high - last_low
        if candle_range > 0:
            if "LONG" in tech_signal:
                candle_progress_pct = (price - last_low)  / candle_range * 100
            elif "SHORT" in tech_signal or "ВЫХОД" in tech_signal:
                candle_progress_pct = (last_high - price) / candle_range * 100
            else:
                candle_progress_pct = (price - last_low)  / candle_range * 100
            candle_progress_pct = max(0.0, min(100.0, candle_progress_pct))

        if candle_progress_pct >= 80:
            candle_progress_note = f"⏳ <b>Поздний вход:</b> свеча пройдена на {candle_progress_pct:.0f}%."
        elif candle_progress_pct >= 55:
            candle_progress_note = f"⚠️ Свеча пройдена на {candle_progress_pct:.0f}% - вход с осторожностью."
        else:
            candle_progress_note = f"✅ Свеча пройдена на {candle_progress_pct:.0f}% - вход актуален."
    except Exception:
        pass

    # 🟢 ДНЕВНОЙ ATR (От 30-дневного df_daily_res)
    daily_atr_progress_pct  = 0.0
    daily_atr_progress_note = ""
    try:
        if df_daily_res is not None and not isinstance(df_daily_res, Exception) and len(df_daily_res) >= 5:
            daily_ranges = (df_daily_res["high"] - df_daily_res["low"]).tail(14)
            avg_daily_atr = float(daily_ranges.mean())
            today_high = float(df_daily_res["high"].iloc[-1])
            today_low  = float(df_daily_res["low"].iloc[-1])
            today_range = today_high - today_low
            if avg_daily_atr > 0:
                daily_atr_progress_pct = today_range / avg_daily_atr * 100
                pct = round(daily_atr_progress_pct)
                if daily_atr_progress_pct >= 90:
                    daily_atr_progress_note = f"🔴 <b>Дневной ATR исчерпан на {pct}%</b> - день выдохся."
                elif daily_atr_progress_pct >= 70:
                    daily_atr_progress_note = f"🟡 Дневной ATR пройден на {pct}% - потенциал ограничен."
                else:
                    daily_atr_progress_note = f"🟢 Дневной ATR пройден на {pct}% - пространство есть."
    except Exception as atr_err:
        logger.debug(f"Daily ATR error {ticker}: {atr_err}")

    # Дивидендная отсечка: LONG прямо перед отсечкой блокируется детерминированно
    # (независимо от ИИ и от /ai off) - гэп вниз после отсечки съедает движение.
    if (div_check.get("block") and "LONG" in tech_signal
            and "BLOCKED" not in final_signal and "СТОП" not in final_signal):
        final_signal = f"🚫 {tech_signal} - СТОП (дивидендная отсечка)"

    result = {
        "ticker": ticker, "name": name, "sector": sector, "tf": tf,
        "price": price, "atr": round(atr, 2), "atr_raw": atr, "atr_pct": round(atr / price * 100, 2),
        "catalyst": catalyst, "cut_reason": cut_reason, "rvol": _rvol,
        "tech_signal": tech_signal, "tech_score": tech_score, "tech_reasons": tech_reasons,
        "regime": regime, "imoex_regime": imoex_regime, "htf_trend": htf_trend, "pd_levels": pd_levels,
        "pd_level_name": pd_level_name, "pd_level_dist": pd_level_dist, "macd_div": macd_div, "session": session,
        "news_items": news_items, "news_ai": news_ai, "final_signal": final_signal,
        "sl_tp": sl_tp, "supports": supports, "resistances": resistances, "candle": detect_candle_pattern(df_closed),
        "vol_ratio": round(_safe_vol_ratio(df_closed["vol_ratio"].iloc[-1]), 2), "time_warning": session.get("warning", ""),
        "calendar": cal_check, "dividend": div_check, "sector_modifier": sector_check,
        "driver_warn": driver_warn,
        "index_warn": index_part_warn, # <-- ДОБАВЛЕНО ДЛЯ ШАГА 4
        "liquidity_tier": liquidity_tier, "liquidity_warn": liquidity_warn,
        "candle_progress_pct": round(candle_progress_pct, 1), "candle_progress_note": candle_progress_note,
        "daily_atr_progress_pct": round(daily_atr_progress_pct, 1), "daily_atr_progress_note": daily_atr_progress_note,
        "price_anomaly": price_anomaly, "edisclosure_items": edisclosure_items[:3],
        "mtf_trends": mtf_trends, "daily_poc": daily_poc, "gates_summary": gates_summary,
}

    # 🟢 /export_log читает RK_SIGNAL_LOG, но ничего и никогда в этот ключ не
    # писало - команда всегда отвечала "лог пуст", хотя её собственное
    # сообщение обещало "записи появляются автоматически при каждом /analyze
    # и при работе сканера". Пишем сюда при каждом успешном analyze_stock -
    # и при ручном /analyze, и при каждом тикере автоскана.
    try:
        _rpush_log(RK_SIGNAL_LOG, {
            "ts": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "ticker": ticker, "tf": tf, "price": price,
            "tech_signal": tech_signal, "tech_score": tech_score,
            "final_signal": final_signal,
            "filter_status": news_ai.get("filter_status", ""),
            "event_type": news_ai.get("event_type", ""),
            "event_weight": news_ai.get("event_weight", 0),
            "ai_summary": news_ai.get("summary", ""),
            "ai_skip_reason": news_ai.get("ai_skip_reason", ""),
            "macd_div": macd_div, "htf_trend": htf_trend, "imoex_regime": imoex_regime.get("regime", "") if isinstance(imoex_regime, dict) else "",
            "candle_progress_pct": round(candle_progress_pct, 1),
            "daily_atr_progress_pct": round(daily_atr_progress_pct, 1),
        }, max_len=5000)
    except Exception as log_err:
        logger.debug(f"RK_SIGNAL_LOG append {ticker}: {log_err}")

    # 🟢 /why: decision_log раньше писался только для сигналов автоскана
    # (_evaluate_and_edit_signal), а после ручного /analyze /why отвечал "нет
    # сохранённого решения", хотя сам обещал "скан или /analyze". run_ai=False -
    # предварительный проход сканера по всему вотчлисту: решение там ещё не принято
    # (его запишет _evaluate_and_edit_signal), поэтому не затираем его статусом PENDING.
    if run_ai:
        try:
            _gs = gates_summary or {}
            _min_sc = get_bot_settings()["min_tech_score_confirmed"]
            _has_dir = "LONG" in tech_signal or "SHORT" in tech_signal
            _conflicts = " / ".join(filter(None, [
                (sector_check.get("warning_ru") or "")[:60],
                (driver_warn or "")[:60],
                (index_part_warn or "")[:60],
            ]))
            if "СТОП" in final_signal or "BLOCKED" in final_signal:
                _final_res = "BLOCK"
            elif "WEAK" in final_signal:
                _final_res = "WEAK"
            elif "CONFIRMED" in final_signal:
                _final_res = "PASS"
            else:
                _final_res = "NO_SIGNAL" if not _has_dir else "PENDING"
            _save_last_decision(ticker, [
                {"gate": "Технические гейты", "result": "PASS" if _has_dir else "NO_SIGNAL",
                 "detail": (f"{tech_signal}: trend {_gs.get('trend_score')}/{_gs.get('min_trend')} | "
                            f"объём {_gs.get('vol_percentile')}% (мин {_gs.get('min_vol_p')}%) | "
                            f"exec {_gs.get('exec_score')}/{_gs.get('exec_min')}") if _gs else f"{tech_signal}: нет данных гейтов"},
                {"gate": "Технический score", "result": "PASS" if tech_score >= _min_sc else "WEAK",
                 "detail": f"{tech_score} (порог {_min_sc})"},
                {"gate": "Календарь/ЦБ",
                 "result": "BLOCK" if cal_check.get("block") else ("WARN" if cal_check.get("warning") else "PASS"),
                 "detail": cal_check.get("warning") or "нет значимых событий"},
                {"gate": "Дивиденды/отсечка",
                 "result": "BLOCK" if div_check.get("block") else ("WARN" if div_check.get("dividend_info") else "PASS"),
                 "detail": div_check.get("dividend_info") or "нет отсечки рядом"},
                {"gate": "AI новостной фон", "result": news_ai.get("filter_status", "") or "-",
                 "detail": (f"weight={news_ai.get('event_weight', 0)}, confidence={news_ai.get('confidence', 0)}%"
                            f" - {news_ai.get('summary', '')}").strip()},
                {"gate": "Конфликты (сектор/сырьё/индекс)",
                 "result": "WARN" if (sector_check.get("conflict") or driver_conflict or index_part_conflict) else "PASS",
                 "detail": _conflicts or "нет"},
                {"gate": "Итоговый сигнал", "result": _final_res, "detail": final_signal},
            ], "BLOCKED" if _final_res == "BLOCK" else (news_ai.get("filter_status", "") or "-"))
        except Exception as _why_err:
            logger.debug(f"_save_last_decision {ticker}: {_why_err}")

    return result

def format_analysis(result: dict, show_news: bool = True) -> str:
    if "error" in result:
        return f"❌ {esc(result['error'])}"

    ticker = result["ticker"]; name = result["name"]; sector = result["sector"]
    tf = result["tf"]; price = result["price"]; atr_pct = result["atr_pct"]
    ts = result["tech_signal"]; tscore = result["tech_score"]; treasons = result["tech_reasons"]
    regime = result["regime"]; imoex = result.get("imoex_regime"); final = result["final_signal"]
    candle = result["candle"]; vol_r = result["vol_ratio"]
    news = result.get("news_items", []); time_warn = result.get("time_warning", "")

    bars = "█" * (tscore // 10) + "░" * (10 - tscore // 10)

    htf    = result.get("htf_trend", {})
    pd_lev = result.get("pd_levels", {})
    pd_nm  = result.get("pd_level_name", "")
    sess   = result.get("session", {})
    cal    = result.get("calendar", {})

    lines = [
        f"📊 <b>{esc(ticker)} - {esc(name)}</b> | {esc(sector.upper())}",
        f"⏱ <b>{tf}</b>  |  💰 <b>{fmt_price(price)} ₽</b>  |  ATR {atr_pct:.2f}%  |  Объём x{vol_r:.1f}",
    ]

    liq_warn = result.get("liquidity_warn", "")
    if liq_warn:
        lines.append(liq_warn)

    if sess:
        warn = f" - {esc(sess['warning'])}" if sess.get("warning") else ""
        lines.append(f"🕐 {esc(sess['label'])}{warn}")

    if cal and cal.get("warning"):
        cal_block = cal.get("block", False)
        lines.append(f"{'🚫' if cal_block else '⚠️'} <b>КАЛЕНДАРЬ:</b> {esc(cal['warning'])}")

    div_info = result.get("dividend", {})
    if div_info.get("dividend_info"):
        div_e = "🚫" if div_info.get("block") else "ℹ️"
        lines.append(f"{div_e} <b>ДИВИДЕНДЫ:</b> {esc(div_info['dividend_info'])}")

    sec_mod = result.get("sector_modifier", {})
    drv_warn = result.get("driver_warn", "")
    idx_warn = result.get("index_warn", "")
    if idx_warn:
        lines.append(f"🏛 <b>ИНДЕКС:</b> {idx_warn}")
    if drv_warn:
        lines.append(f"🛢 <b>ПОВОДЫРЬ:</b> {drv_warn}")
    if sec_mod.get("warning_ru"):
        lines.append(f"🌍 <b>СЕКТОР:</b> {esc(sec_mod['warning_ru'])}")

    lines.append("")

    if htf and htf.get("label"):
        lines.append(f"<b>{esc(htf['label'])}</b>")

    if imoex:
        slope_arrow = "↑" if imoex.get("slope_10d", 0) > 0 else "↓"
        imoex_price = imoex.get("price", 0)  
        tk_used = imoex.get("ticker_used", "MOEX")
        price_part = f"{tk_used}: {fmt_price(imoex_price)} ₽  " if imoex_price else ""
        lines.append(
            f"<b>🏛 {esc(imoex['label'])}</b>  "
            f"{price_part}{slope_arrow}{imoex.get('slope_10d',0):+.2f}%"
        )

    mtf = result.get("mtf_trends", {})
    if mtf:
        lines.append("<b>📊 КОНТЕКСТ ТРЕНДОВ (MTF):</b>")
        lines.append(f"• на 15m: {esc(mtf.get('15m', 'неизвестно'))}")
        lines.append(f"• на 1h:  {esc(mtf.get('1h',  'неизвестно'))}")
        lines.append(f"• на 4h:  {esc(mtf.get('4h',  'неизвестно'))}")
        lines.append("")

    if pd_lev:
        pdh = pd_lev.get("pdh", 0); pdl = pd_lev.get("pdl", 0)
        pdc = pd_lev.get("pdc", 0); gap = pd_lev.get("gap_pct", 0)
        pd_line = f"📅 PDH: {fmt_price(pdh)}  PDL: {fmt_price(pdl)}  PDC: {fmt_price(pdc)}"
        if abs(gap) > 0.3:
            pd_line += f"  Гэп: {gap:+.2f}%"
        if pd_nm:
            pd_line += f"  ⚡ Цена у <b>{pd_nm}</b>"
        lines.append(pd_line)

    poc = result.get("daily_poc")
    if poc:
        lines.append(f"📊 <b>HVN (зона макс. объёма):</b> {fmt_price(poc)} ₽")
    lines.append("")

    lines += [
        f"<b>🔧 ТЕХНИЧЕСКИЙ АНАЛИЗ</b>",
        f"{ts} (Скор: {tscore}/100)",
        f"<code>{bars}</code>",
        f"Факторы: {esc(', '.join(treasons[:3]))}",
        f"Состояние: {esc(regime['label'])}",
    ]
    if candle and candle != "Обычная свеча":
        lines.append(f"Свеча: {esc(candle)}")

    # 🤖 КРАТКИЙ БЛОК ИИ (Статус без текста новостей)
    lines += ["", "<b>🤖 AI ФИЛЬТР</b>"]
    news_ai = result.get("news_ai", {})
    fs      = news_ai.get("filter_status", "PENDING")
    ew      = news_ai.get("event_weight", 0)
    summ    = news_ai.get("summary", "")
    fs_emoji = {"CONFIRMED": "✅", "WEAK": "🟡", "WATCH": "👀",
                "BLOCKED": "🚫", "NEWS_ONLY": "📢", "PENDING": "⏳"}.get(fs, "⚪")
    ew_sign = f"+{ew}" if ew > 0 else str(ew)

    lines.append(f"{fs_emoji} <b>{fs}</b>  |  Вес: {ew_sign}/10")
    if summ:
        lines.append(f"<i>{esc(summ)}</i>")

    lines += ["", f"<b>🎯 СИГНАЛ: {esc(final)}</b>"]
    if time_warn:
        lines.append(f"<i>{esc(time_warn)}</i>")

    candle_note = result.get("candle_progress_note", "")
    if candle_note:
        lines.append(candle_note)

    daily_atr_note = result.get("daily_atr_progress_note", "")
    if daily_atr_note:
        lines.append(daily_atr_note)

    sl_tp = result.get("sl_tp", {})
    if sl_tp:
        atr = result.get("atr", 0)
        price = result.get("price", 0)
        if atr and price:
            dist_to_tp1 = abs(sl_tp.get("tp1", price) - price)
            if dist_to_tp1 > atr * 1.5:
                lines.append(f"⚠️ <i>TP1 далеко: {dist_to_tp1/atr:.1f}×ATR - вход с повышенным риском</i>")
            dist_to_sl = abs(price - sl_tp.get("sl", price))
            if dist_to_sl > atr:
                lines.append(f"⚠️ <i>SL широкий: {dist_to_sl/atr:.1f}×ATR</i>")

    if sl_tp:
        lines += [
            "", "<b>📐 ЦЕЛИ (ИНТРАДЕЙ)</b>",
            f"STOP: {fmt_price(sl_tp['sl'])} ₽  ({sl_tp['risk_pct']:.2f}% риск)",
            f"TP1:  {fmt_price(sl_tp['tp1'])} ₽",
            f"TP2:  {fmt_price(sl_tp['tp2'])} ₽  (R/R {sl_tp['rr_ratio']:.1f})",
        ]
        if sl_tp.get("tp3"):
            lines.append(f"TP3:  {fmt_price(sl_tp['tp3'])} ₽")
        if sl_tp.get("warn"):
            lines.append(sl_tp["warn"])

    # 🟢 ПОКАЗЫВАЕМ СПИСОК НОВОСТЕЙ ТОЛЬКО ЕСЛИ show_news=True (для ручного /analyze)
    if show_news and news:
        fact_news       = [it for it in news if it.get("is_fact") and not it.get("is_corporate")]
        commodity_news  = [it for it in news if it.get("is_commodity")]
        sector_news_list = [it for it in news if it.get("is_sector_news")]
        macro_news      = [it for it in news if it.get("is_macro")]

        if fact_news:
            lines += ["", "📌 <b>RSS факты:</b>"]
            for it in fact_news[:2]:
                w   = it.get("weight", 0)
                w_e = "🟢" if w > 2 else ("🔴" if w < -2 else "⚪")
                lines.append(f"{w_e} {esc(news_display_text(it, 90))}")

        if commodity_news:
            lines += ["", "🌍 <b>Мировой рынок:</b>"]
            for it in commodity_news[:3]:
                age = int(it.get("age_min", 0))
                age_str = f"{age}м" if age < 60 else f"{age//60}ч"
                lines.append(f"  • {esc(news_display_text(it, 90))}  <i>({age_str})</i>")

        if sector_news_list:
            lines += ["", "🏢 <b>Сектор:</b>"]
            for it in sector_news_list[:3]:
                age = int(it.get("age_min", 0))
                age_str = f"{age}м" if age < 60 else f"{age//60}ч"
                lines.append(f"  • {esc(news_display_text(it, 90))}  <i>({age_str})</i>")

        if macro_news:
            lines += ["", "🏛 <b>Макро:</b>"]
            for it in macro_news[:2]:
                age = int(it.get("age_min", 0))
                age_str = f"{age}м" if age < 60 else f"{age//60}ч"
                lines.append(f"  ⚠️ {esc(news_display_text(it, 90))}  <i>({age_str})</i>")

    lines += [
        "",
        f"<i>⏰ {msk_now().strftime('%d.%m.%Y %H:%M')} МСК</i>",
        "<i>⚠️ Фьючерсы закрываются в 23:50. Акции в минусе - тоже.</i>",
    ]
    return "\n".join(lines)


_user_state: dict = {}

def get_user_state(chat_id: int) -> dict:
    return _user_state.get(chat_id, {"mode": "mid", "tf": DEFAULT_TF})

def set_user_state(chat_id: int, **kwargs):
    s = get_user_state(chat_id)
    s.update(kwargs)
    _user_state[chat_id] = s

def _load_figi_from_file():
    try:
        data = _load_json(RK_FIGI, FIGI_FILE, {})
        if not data:
            return 0
        updated = 0
        for ticker, info in data.items():
            if ticker in MOEX_STOCKS and info.get("figi"):
                old_entry = MOEX_STOCKS[ticker]
                MOEX_STOCKS[ticker] = (info["figi"], old_entry[1], old_entry[2])
                if info.get("currency") and info["currency"].lower() not in ("rub", ""):
                    _instrument_currency[info["figi"]] = info["currency"].lower()
                updated += 1
        if updated:
            logger.info(f"FIGI loaded from Redis/file: {updated} tickers updated")
        return updated
    except Exception as e:
        logger.warning(f"Failed to load FIGI: {e}")
        return 0

def _futures_base_code(ticker: str) -> str:
    """
    Извлекает базовый код фьючерса из его тикера универсально для любой
    длины префикса. Раньше был ticker[:2] - работает для текущего набора
    (Si, Eu, Ri, Br...), но молча ломается для любого будущего тикера с
    3+ буквенным префиксом. Ищем букву месяца по стандарту фьючерсов
    (F,G,H,J,K,M,N,Q,U,V,X,Z) перед цифрами года - всё что до неё
    и есть базовый код, независимо от длины.
    """
    m = re.match(r'^([A-Za-z]+?)([FGHJKMNQUVXZ])(\d+)$', ticker.upper())
    if m:
        return m.group(1)
    return ticker[:2].upper()  

async def fetch_nearest_futures() -> dict:
    headers = {
        "Authorization": f"Bearer {TINKOFF_TOKEN}",
        "Content-Type": "application/json",
    }
    result = {}
    try:
        timeout = aiohttp.ClientTimeout(total=20)
        connector = aiohttp.TCPConnector(ssl=_TRUSTED_SSL_CTX)
        async with aiohttp.ClientSession(timeout=timeout, connector=connector) as session:
            async with session.post(
                f"{TINKOFF_API}/tinkoff.public.invest.api.contract.v1.InstrumentsService/Futures",
                headers=headers,
                json={"instrumentStatus": "INSTRUMENT_STATUS_BASE"},
            ) as r:
                if r.status != 200:
                    logger.warning(f"GetFutures: HTTP {r.status}")
                    return {}
                data = await r.json()

        now = datetime.now(timezone.utc)
        by_base: dict[str, list] = {}
        for inst in data.get("instruments", []):
            ticker   = inst.get("ticker", "")
            figi     = inst.get("figi", "") or inst.get("uid", "")
            exp_str  = inst.get("expirationDate", "")
            exchange = inst.get("exchange", "")
            if not figi or not ticker:
                continue
            # Если exchange пустой или неизвестный — пропускаем (не биржевой инструмент)
            # Регистр API не гарантирован (forts_evening / FORTS_EVENING) - сравниваем по
            # префиксу без учёта регистра, чтобы фильтр не выкинул все контракты разом.
            if exchange and not exchange.upper().startswith(("FORTS", "MOEX", "TINKOFF")):
                logger.debug(f"fetch_nearest_futures: skip {ticker} exchange={exchange}")
                continue
            base = _futures_base_code(ticker)
            try:
                exp_dt = datetime.fromisoformat(exp_str.replace("Z", "+00:00"))
            except Exception:
                continue
            if exp_dt < now:
                continue
            by_base.setdefault(base, []).append({
                "ticker": ticker,
                "figi":   figi,
                "expiry": exp_dt,
            })

        for base, contracts in by_base.items():
            _srt = sorted(contracts, key=lambda x: x["expiry"])
            _ok = [c for c in _srt if c["expiry"] >= now + timedelta(days=FUT_ROLL_DAYS)]
            result[base] = _ok[0] if _ok else _srt[0]      # v46: не торгуем контракт в последние FUT_ROLL_DAYS дней

        for code, info in list(FUTURES.items()):
            base = _futures_base_code(code)
            if base in result:
                near = result[base]
                old  = FUTURES[code]
                FUTURES[code] = (near["figi"],) + old[1:]
                FUT_LIVE_TICKER[code] = near["ticker"]
                if code in FUTURES_USD_PRICED and FUT_CONVERT_USD:
                    _instrument_currency[near["figi"]] = "usd"        # v51: раньше после обновления FIGI конвертация USD→RUB терялась
                logger.debug(f"Futures {code}: FIGI → {near['figi']} (exp {near['expiry'].date()})")

        save_data = {k: {"ticker": v["ticker"], "figi": v["figi"],
                         "expiry": v["expiry"].isoformat()}
                     for k, v in result.items()}
        _save_json(RK_FUT_EXP, FUTURES_EXPIRY_FILE, save_data)
        logger.info(f"Futures FIGI updated: {len(result)} base assets")
        if not result:
            logger.warning("fetch_nearest_futures: NO futures found! Exchange filter may be too strict.")

    except Exception as e:
        logger.error(f"fetch_nearest_futures: {e}")

    return result

async def update_figi_data() -> tuple:
    """Обновляет FIGI из Tinkoff API. Возвращает (count, err, updated_list, not_found_list, fut_count)."""
    headers = {
        "Authorization": f"Bearer {TINKOFF_TOKEN}",
        "Content-Type": "application/json",
    }
    try:
        timeout = aiohttp.ClientTimeout(total=30)
        api_index = {}

        def _index_instrument(ticker: str, inst: dict, default_currency: str) -> None:
            """Индексирует инструмент по тикеру, не давая валютному инструменту
            (доллар/др.) затирать уже найденный рублёвый с ТЕМ ЖЕ тикером -
            короткие тикеры типа "T" совпадают у разных бумаг на разных
            биржах (Т-Банк на MOEX и AT&T на NYSE оба "T"), и раньше
            последний обработанный инструмент с совпавшим тикером просто
            перезатирал предыдущий, независимо от того, тот ли это рынок."""
            currency = inst.get("currency", default_currency).lower()
            existing = api_index.get(ticker)
            if existing and existing.get("currency", "rub").lower() == "rub" and currency != "rub":
                logger.info(
                    f"update_figi_data: тикер '{ticker}' (currency={currency}) пропущен - "
                    f"уже есть рублёвый инструмент с тем же тикером"
                )
                return
            api_index[ticker] = {
                "figi": inst["figi"], "name": inst.get("name", ""),
                "uid": inst.get("uid", ""), "currency": currency,
            }

        connector = aiohttp.TCPConnector(ssl=_TRUSTED_SSL_CTX)
        async with aiohttp.ClientSession(timeout=timeout, connector=connector) as session:
            async with session.post(
                f"{TINKOFF_API}/tinkoff.public.invest.api.contract.v1.InstrumentsService/Shares",
                headers=headers, json={"instrumentStatus": "INSTRUMENT_STATUS_BASE"},
            ) as r1:
                if r1.status == 200:
                    shares_data = await r1.json()
                    for inst in shares_data.get("instruments", []):
                        ticker = inst.get("ticker", "")
                        if ticker and inst.get("figi"):
                            _index_instrument(ticker, inst, "rub")

            async with session.post(
                f"{TINKOFF_API}/tinkoff.public.invest.api.contract.v1.InstrumentsService/DepositoryReceipts",
                headers=headers, json={"instrumentStatus": "INSTRUMENT_STATUS_BASE"},
            ) as r2:
                if r2.status == 200:
                    dr_data = await r2.json()
                    for inst in dr_data.get("instruments", []):
                        ticker = inst.get("ticker", "")
                        if ticker and inst.get("figi"):
                            _index_instrument(ticker, inst, "usd")

        updated, not_found = [], []

        TICKER_ALIASES = {
            "CIAN":  ["CIAN", "CNRU"],
            "FIXP":  ["FIXP", "FIXRU", "FIXR"],
            "VKCO":  ["VKCO", "VKRU"],
            "OZON":  ["OZON", "OZONRU"],
            "YDEX":  ["YDEX", "YDEXRU"],
            "TCSG":  ["TCSG", "TCS", "T"],
            "T":     ["TCSG", "TCS", "T"],  # TCSG/TCS однозначны, "T" совпадает с AT&T на NYSE - проверяем последним
            "X5":    ["X5", "FIVE"],
            "FIXR":  ["FIXR", "FIXP", "FIXRU"],
            "RAGR":  ["RAGR", "AGRO", "RARG"], # <-- Добавлено для Русагро
}

        for ticker in list(MOEX_STOCKS.keys()):
            
            candidates = TICKER_ALIASES.get(ticker, [ticker])
            found = None
            for candidate in candidates:
                if candidate in api_index:
                    found = api_index[candidate]
                    break
            if found:
                old_entry = MOEX_STOCKS[ticker]
                MOEX_STOCKS[ticker] = (found["figi"], old_entry[1], old_entry[2])
                
                curr = found.get("currency", "rub").lower()
                _instrument_currency[found["figi"]] = curr
                if curr not in ("rub", ""):
                    logger.info(f"Currency flag: {ticker} figi={found['figi']} currency={curr}")
                updated.append(ticker)
                if candidates[0] != ticker:
                    logger.info(f"FIGI alias match: {ticker} → found as {candidates}")
            else:
                # Fallback: поиск через FindInstrument
                try:
                    fallback_connector = aiohttp.TCPConnector(ssl=_TRUSTED_SSL_CTX)
                    async with aiohttp.ClientSession(timeout=aiohttp.ClientTimeout(total=10), connector=fallback_connector) as fallback_session:
                        async with fallback_session.post(
                            f"{TINKOFF_API}/tinkoff.public.invest.api.contract.v1.InstrumentsService/FindInstrument",
                            headers=headers,
                            json={"query": ticker, "instrumentKind": "INSTRUMENT_TYPE_SHARE",
                                  "apiTradeAvailableFlag": False},
                        ) as fr:
                            if fr.status == 200:
                                fdata = await fr.json()
                                finsts = fdata.get("instruments", [])
                                if finsts:
                                    found_figi = finsts[0].get("figi", "")
                                    if found_figi and found_figi.startswith("BBG"):
                                        old_entry = MOEX_STOCKS[ticker]
                                        MOEX_STOCKS[ticker] = (found_figi, old_entry[1], old_entry[2])
                                        _instrument_currency[found_figi] = finsts[0].get("currency", "rub").lower()
                                        updated.append(ticker)
                                        logger.info(f"FIGI fallback FindInstrument: {ticker} -> {found_figi}")
                                        continue
                except Exception as fe:
                    logger.debug(f"FindInstrument fallback for {ticker}: {fe}")
                not_found.append(ticker)

        fut_updated = 0
        try:
            fut_connector = aiohttp.TCPConnector(ssl=_TRUSTED_SSL_CTX)
            async with aiohttp.ClientSession(timeout=timeout, connector=fut_connector) as session:
                async with session.post(
                    f"{TINKOFF_API}/tinkoff.public.invest.api.contract.v1.InstrumentsService/Futures",
                    headers=headers, json={"instrumentStatus": "INSTRUMENT_STATUS_BASE"},
                ) as r3:
                    if r3.status == 200:
                        fdata = await r3.json()
                        fut_index = {
                            i.get("ticker", ""): (i.get("figi", "") or i.get("uid", ""))
                            for i in fdata.get("instruments", [])
                            if i.get("figi") or i.get("uid")
                        }
                        for code in list(FUTURES.keys()):
                            if code in fut_index:
                                old = FUTURES[code]
                                FUTURES[code] = (fut_index[code],) + old[1:]
                                fut_updated += 1
                        api_index.update({k: {"figi": v} for k, v in fut_index.items()})
        except Exception as fe:
            logger.warning(f"Futures FIGI update error: {fe}")

        _save_json(RK_FIGI, FIGI_FILE, api_index)

        logger.info(f"FIGI updated successfully: stocks & GDR {len(updated)} OK, futures {fut_updated} OK, not_found {len(not_found)}")
        return len(updated) + fut_updated, None, updated, not_found, fut_updated

    except Exception as e:
        logger.error(f"FIGI update failed: {e}")
        return None, str(e)


@admin_only
async def cmd_ai_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Команда /ai — переключить ИИ вкл/выкл."""
    new_state = not get_ai_enabled()
    set_ai_enabled(new_state)
    global MAIN_MENU_KEYBOARD, MENU_BUTTON_LABELS
    MAIN_MENU_KEYBOARD = _build_main_menu_keyboard()
    MENU_BUTTON_LABELS = {
        btn.text for row in MAIN_MENU_KEYBOARD.keyboard for btn in row
    }
    icon = "🟢" if new_state else "🔴"
    status = "включены" if new_state else "выключены"
    await update.message.reply_text(
        f"{icon} <b>Все ИИ-функции {status}</b>\n"
        f"{'Бот будет использовать Gemini + Groq + OpenRouter для анализа новостей и сигналов.' if new_state else 'Сканер работает по технике без ИИ. Новости не классифицируются.'}",
        parse_mode="HTML",
        reply_markup=MAIN_MENU_KEYBOARD
    )


def _refresh_main_menu() -> None:
    """Пересобирает клавиатуру (надпись кнопки зависит от состояния) и набор её подписей."""
    global MAIN_MENU_KEYBOARD, MENU_BUTTON_LABELS
    MAIN_MENU_KEYBOARD = _build_main_menu_keyboard()
    MENU_BUTTON_LABELS = {btn.text for row in MAIN_MENU_KEYBOARD.keyboard for btn in row}

@admin_only
async def cmd_weekend_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/weekend - включить/выключить брифинг выходного дня. /weekend on | off - явно."""
    arg = (context.args[0].lower() if getattr(context, "args", None) else "")
    if arg in ("on", "вкл", "1"):
        new_state = True
    elif arg in ("off", "выкл", "0"):
        new_state = False
    else:
        new_state = not get_weekend_briefing_enabled()
    ok = set_weekend_briefing_enabled(new_state)
    _refresh_main_menu()
    icon = "🟢" if new_state else "🔴"
    if new_state:
        body = ("По субботам и воскресеньям с 09:00 до 22:00 МСК бот снова будет раз в час "
                "проверять накопившийся фон и присылать брифинг (если есть о чём).")
    else:
        body = ("Брифинг не собирается вообще: ни лент, ни новостей по компаниям, ни вызовов ИИ - "
                "ресурсы на него не тратятся. Фоновый гео-скан и дайджест продолжают работать: "
                "на них опираются секторальные факторы в сигналах.")
    if not ok:
        body += "\n⚠️ Redis недоступен - настройка сбросится после перезапуска бота."
    await update.message.reply_text(
        f"{icon} <b>Брифинг выходного дня {'включён' if new_state else 'выключен'}</b>\n{body}",
        parse_mode="HTML", reply_markup=MAIN_MENU_KEYBOARD)

@admin_only
async def cmd_futures_toggle(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Команда /futures_toggle — включить/выключить автоскан фьючерсов
    (broadcast сигналов), не трогая сам список отслеживаемых контрактов."""
    new_state = not get_futures_scan_enabled()
    set_futures_scan_enabled(new_state)
    icon = "🟢" if new_state else "🔴"
    status = "включён" if new_state else "выключен"
    await update.message.reply_text(
        f"{icon} <b>Автоскан фьючерсов {status}</b>\n"
        f"{'Бот снова будет присылать сигналы по фьючерсам из /futures_list.' if new_state else 'Список отслеживаемых фьючерсов не тронут - просто сигналы по ним не рассылаются. Включить обратно: /futures_toggle'}",
        parse_mode="HTML",
    )

async def cmd_ai_memory(update: Update, context: ContextTypes.DEFAULT_TYPE):
    mem = _load_ai_memory()
    if not mem:
        await update.message.reply_text("🧠 Память ИИ пока пуста. Накапливается статистика...")
        return
    lines = ["🧠 <b>AI Memory — Точность ИИ по категориям новостей</b>\n"]
    for ev_type, stats in sorted(mem.items(), key=lambda x: -x[1].get("total", 0)):
        total = stats.get("total", 0)
        hits = stats.get("hits", 0)
        acc = (hits / total * 100) if total > 0 else 0
        mult = get_ai_category_multiplier(ev_type)
        status_e = "🟢" if acc >= 70 else ("🟡" if acc >= 50 else "🔴")
        lines.append(f"{status_e} <b>{esc(ev_type)}</b>: точность <b>{acc:.1f}%</b> ({hits}/{total}) [x{mult:.2f}]")
    await update.message.reply_text("\n".join(lines), parse_mode="HTML")


def _build_main_menu_keyboard() -> ReplyKeyboardMarkup:
    ai_label = "🟢 ИИ: ВКЛ" if get_ai_enabled() else "🔴 ИИ: ВЫКЛ"
    weekend_label = "🗞 Брифинг: ВКЛ" if get_weekend_briefing_enabled() else "🗞 Брифинг: ВЫКЛ"
    kb = ReplyKeyboardMarkup(
        [
            [KeyboardButton("📊 Анализ"), KeyboardButton("🔍 Скан")],
            [KeyboardButton("🗂 Ватчлист"), KeyboardButton("📂 Сделки")],
            [KeyboardButton("📈 Фьючерсы"), KeyboardButton("🚀 Памп/Дамп")],
            [KeyboardButton("📅 Календарь"), KeyboardButton("⚙️ Режим")],
            [KeyboardButton("📰 Новости"), KeyboardButton("🔧 Настройки бота")],
            [KeyboardButton(ai_label), KeyboardButton(weekend_label)],
            [KeyboardButton("🔍 Диагностика")],
            [KeyboardButton("📈 Стата сигналов"), KeyboardButton("ℹ️ Помощь")],
            [KeyboardButton("❌ Скрыть меню")],
        ],
        resize_keyboard=True,
        is_persistent=True,
    )
    return kb

MAIN_MENU_KEYBOARD = _build_main_menu_keyboard()

AI_MENU_LABELS = {"🟢 ИИ: ВКЛ", "🔴 ИИ: ВЫКЛ"}
WEEKEND_MENU_LABELS = {"🗞 Брифинг: ВКЛ", "🗞 Брифинг: ВЫКЛ"}

MENU_BUTTON_LABELS: set[str] = {
    btn.text for row in MAIN_MENU_KEYBOARD.keyboard for btn in row
}

async def _set_bot_commands(app):
    """Регистрирует команды в кнопке 'Меню' Telegram (выпадающий список)."""
    commands = [
        BotCommand("start",       "🏛 Главное меню"),
        BotCommand("menu",        "📋 Показать кнопочное меню снизу"),
        BotCommand("analyze",     "📊 Анализ тикера: /analyze SBER"),
        BotCommand("scan",        "🔍 Сканер сигналов сейчас"),
        BotCommand("scan_start",  "▶️ Автосигналы каждые 30 мин"),
        BotCommand("scan_stop",   "⏹ Выключить автосигналы"),
        BotCommand("watchlist",   "🗂 Мой ватчлист"),
        BotCommand("add",         "➕ Добавить тикер: /add GAZP"),
        BotCommand("remove",      "➖ Удалить тикер"),
        BotCommand("add_all",     "📋 Добавить все акции"),
        BotCommand("all_tickers", "📜 Список всех инструментов"),
        BotCommand("trades",      "📂 Открытые сделки"),
        BotCommand("autotrade",   "🤖 Автоторговля v1 (вкл/выкл, статус)"),
        BotCommand("panic",       "🛑 Закрыть все авто-позиции и выключить"),
        BotCommand("report",      "📋 Отчёт: воронка отсечений, исходы, автоторговля"),
        BotCommand("newsstatus",  "📡 Состояние источников новостей"),
        BotCommand("newsaudit",   "🗑 Что отфильтровал новостной движок"),
        BotCommand("newsstats",   "📊 Как цена реагирует на типы новостей"),
        BotCommand("open_trade",  "✅ Открыть сделку вручную"),
        BotCommand("close_trade", "❌ Закрыть сделку"),
        BotCommand("export_log",  "📤 Выгрузить лог сигналов CSV"),
        BotCommand("futures",     "📈 Анализ фьючерса: /futures SBM6"),
        BotCommand("futures_list","📃 Список фьючерсов FORTS"),
        BotCommand("scan_futures","🔍 Сканер фьючерсов"),
        BotCommand("fadd",        "➕ Добавить фьючерс"),
        BotCommand("fadd_all",    "📋 Добавить все фьючерсы"),
        BotCommand("fremove",     "➖ Удалить фьючерс"),
        BotCommand("pd",          "🚀 Памп/Дамп детектор"),
        BotCommand("news",        "📰 Новости по тикеру: /news SBER"),
        BotCommand("market",      "🏛 Обзор рынка IMOEX"),
        BotCommand("calendar",    "📅 Календарь событий"),
        BotCommand("calendar_add","➕ Добавить событие в календарь"),
        BotCommand("mode",        "⚙️ Режим риска LOW/MID/HARD"),
        BotCommand("tf",          "⏱ Таймфрейм анализа"),
        BotCommand("update_figi", "🔄 Обновить базу FIGI"),
        BotCommand("settings",    "🔧 Настройки бота - пороги сигналов"),
        BotCommand("stats",       "📊 Статистика по закрытым сделкам"),
        BotCommand("outcome_stats","📈 Статистика по всем сигналам (не только сделкам)"),
        BotCommand("compare","📊 Сравнение всех движков и что режут фильтры"),
        BotCommand("export_all","📦 Скачать всю статистику файлом (ZIP)"),
        BotCommand("tlscheck","🔐 Проверка сертификатов источников (Минцифры)"),
        BotCommand("flowcheck","🔎 Проверка источников лонг/шорт и покупок/продаж"),
        BotCommand("why", "🔍 Почему бот принял такое решение по тикеру"),
        BotCommand("sectors",      "🌍 Активные секторальные геополитические факторы"),
        BotCommand("whysector",    "🧭 Почему сектор растёт/падает: /whysector банки"),
        BotCommand("digest",       "🌐 Главные новости мира и РФ и разбор ИИ"),
        BotCommand("sentiment",    "📈 Лонги/шорты физ. и юр. лиц: индекс, сектора, акции"),
        BotCommand("flow",         "💹 Покупки/продажи в акциях: индекс, сектора, акции"),
        BotCommand("diagnostics",    "🔍 Полная диагностика всех систем"),
        BotCommand("ai",             "🤖 Вкл/выкл ИИ одной кнопкой"),
        BotCommand("futures_toggle", "📉 Вкл/выкл автоскан фьючерсов"),
        BotCommand("weekend",      "🗞 Брифинг выходного дня вкл/выкл"),
    ]
    try:
        await app.bot.set_my_commands(commands)
        logger.info(f"Bot commands registered: {len(commands)}")
    except Exception as e:
        logger.warning(f"set_my_commands failed: {e}")

async def cmd_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    text = (
        "🏛 <b>MOEX Intraday Bot</b>\n"
        "Интрадей-сигналы 1-2 эшелона МосБиржи.\n"
        "Работает во время утренней, основной и вечерней сессии (07:00 - 23:50 МСК).\n\n"
        "<b>📊 Функции:</b>\n"
        "/analyze SBER - технический + vwap анализ\n"
        "/watchlist - управление ватчлистом\n"
        "/scan - ручной запуск сканера\n"
        "/scan_start - автосигналы каждые 30 минут\n"
        "/scan_stop - выключить автосигналы\n"
        "/mode - настройки риска (LOW / MID / HARD)\n"
        "/tf - таймфрейм (15m по умолчанию)\n"
        "/trades - открытые позиции\n"
        "/export_log [N] - выгрузить лог сигналов в CSV (по умолч. 1000)\n"
        "/open_trade - открыть сделку вручную\n"
        "/close_trade - закрыть сделку\n"
        "/update_figi - обновить базу FIGI\n\n"
        "<b>📈 Фьючерсы FORTS:</b>\n"
        "/futures CODE - анализ фьючерса (SBM6, BRM6, RIM6...)\n"
        "/scan_futures - сканер фьючерсов\n"
        "/futures_list - все доступные\n"
        "/fadd_all - добавить все сразу\n"
        "/fadd CODE - добавить один\n"
        "/fremove CODE - убрать\n\n"
        "<b>🚀 Памп/Дамп детектор:</b>\n"
        "/pd - найти памп/дамп прямо сейчас\n"
        "/pd futures - только фьючерсы\n"
        "/pd stocks  - только акции\n"
        "Авто-алерты: включаются вместе с /scan_start\n\n"
        "<b>📅 Календарь событий:</b>\n"
        "/calendar - заседания ЦБ, отсечки, события\n"
        "/calendar update - загрузить с MOEX и ЦБ\n"
        "/calendar_add - добавить событие вручную\n\n"
        "<i>⚠️ Фьючерсы закрываются в 23:50. Акции в плюсе - переносятся. SL всегда активен.</i>\n\n"
        "👇 Используй меню снизу или кнопку 'Меню' рядом с полем ввода для быстрого доступа к командам."
    )
    await update.message.reply_text(text, parse_mode="HTML", reply_markup=MAIN_MENU_KEYBOARD)

async def cmd_menu(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Возвращает скрытую кнопочную клавиатуру обратно."""
    await update.message.reply_text(
        "📋 Меню вернул на место.",
        reply_markup=MAIN_MENU_KEYBOARD,
    )

async def cmd_watchlist(update: Update, context: ContextTypes.DEFAULT_TYPE):
    wl = load_watchlist()
    lines = [f"🗂 <b>Мой ватчлист ({len(wl)}/100):</b>\n"]
    for t in wl:
        info = MOEX_STOCKS.get(t)
        if info:
            _, name, sector, *_ = info
            lines.append(f"<code>{t}</code> - {name} <i>({sector})</i>")
        else:
            lines.append(f"<code>{t}</code>")
    lines += ["", "/add TICKER - добавить инструмент",
              "/remove TICKER - удалить инструмент",
              "/clear_watchlist - очистить весь ватчлист"]
    await update.message.reply_text("\n".join(lines), parse_mode="HTML")

async def cmd_all_tickers(update: Update, context: ContextTypes.DEFAULT_TYPE):
    sector_map: dict[str, list] = {}
    for ticker, (_, name, sector, *_) in MOEX_STOCKS.items():
        sector_map.setdefault(sector, []).append(f"<code>{ticker}</code> {name}")
    lines = ["📋 <b>Инструменты МосБиржи (1-2 эшелон)</b>\n"]
    for sector, items in sorted(sector_map.items()):
        lines.append(f"\n<b>{sector.upper()}</b>")
        lines.extend(items)
    text = "\n".join(lines)
    
    chunk_size = 4000
    if len(text) <= chunk_size:
        await update.message.reply_text(text, parse_mode="HTML")
    else:
        chunks, current = [], []
        current_len = 0
        for line in lines:
            if current_len + len(line) + 1 > chunk_size and current:
                await update.message.reply_text("\n".join(current), parse_mode="HTML")
                current, current_len = [], 0
            current.append(line)
            current_len += len(line) + 1
        if current:
            await update.message.reply_text("\n".join(current), parse_mode="HTML")

@admin_only
async def cmd_add(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("Формат: /add TICKER")
        return
    ticker = context.args[0].upper().strip()
    ok, msg = add_to_watchlist(ticker)
    await update.message.reply_text(msg, parse_mode="HTML")

@admin_only
async def cmd_remove(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("Формат: /remove TICKER")
        return
    ticker = context.args[0].upper().strip()
    ok, msg = remove_from_watchlist(ticker)
    await update.message.reply_text(msg, parse_mode="HTML")

@admin_only
async def cmd_add_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    all_tickers = list(MOEX_STOCKS.keys())
    added, skipped = [], []
    for t in all_tickers:
        ok, _ = add_to_watchlist(t)
        (added if ok else skipped).append(t)
    await update.message.reply_text(f"Добавлено: {len(added)}, уже в списке: {len(skipped)}")

@admin_only
async def cmd_clear_watchlist(update: Update, context: ContextTypes.DEFAULT_TYPE):
    args = context.args
    if not args or args[0].lower() != "confirm":
        await update.message.reply_text("Для очистки всего списка введите: /clear_watchlist confirm", parse_mode="HTML")
        return
    save_watchlist([])
    await update.message.reply_text("🗑 Ватчлист успешно очищен.")

@admin_only
async def cmd_add_sector(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        sectors = sorted(set(v[2] for v in MOEX_STOCKS.values()))
        lines = ["📂 <b>Доступные секторы рынка:</b>\n"]
        for s in sectors:
            lines.append(f"<code>/add_sector {s}</code>")
        await update.message.reply_text("\n".join(lines), parse_mode="HTML")
        return
    sector_query = " ".join(context.args).lower().strip()
    to_add = [t for t, v in MOEX_STOCKS.items() if v[2].lower() == sector_query]
    added, skipped = [], []
    for t in to_add:
        ok, _ = add_to_watchlist(t)
        (added if ok else skipped).append(t)
    await update.message.reply_text(f"Добавлено из сектора {sector_query}: {len(added)}")

async def cmd_analyze(update: Update, context: ContextTypes.DEFAULT_TYPE):
    args = context.args
    if not args:
        await update.message.reply_text("Формат: /analyze TICKER [таймфрейм] [режим: low/mid/hard]")
        return
    ticker = args[0].upper()
    tf = args[1].lower() if len(args) > 1 else get_user_state(update.effective_chat.id)["tf"]
    if tf not in TF_MAP:
        tf = DEFAULT_TF

    # 🟢 Раньше третий аргумент (режим) не читался вообще - "/analyze SBER
    # 15m hard" молча анализировал на том режиме, что стоит в /mode, а не
    # на hard. Разовое переопределение только для этого запроса, сохранённую
    # настройку /mode не трогаем.
    mode_override = args[2].lower() if len(args) > 2 else None
    mode_key = mode_override if mode_override in TRADE_MODES else get_user_state(update.effective_chat.id)["mode"]

    msg = await update.message.reply_text(
        f"⏳ Рассчитываю индикаторы для <b>{ticker}</b> [{tf}, {TRADE_MODES[mode_key]['label']}]...", parse_mode="HTML")
    mode_cfg = TRADE_MODES[mode_key]

    try:
        result = await analyze_stock(ticker, tf, mode_cfg)
        text   = format_analysis(result)
    except Exception as e:
        logger.error(f"analyze_stock {ticker}: {e}", exc_info=True)
        await msg.edit_text(
            f"❌ Ошибка при анализе <b>{esc(ticker)}</b>:\n"
            f"<code>{esc(str(e)[:200])}</code>\n\n"
            f"Попробуй ещё раз или проверь /update_figi",
            parse_mode="HTML")
        return

    kb = []
    if "error" not in result:
        kb.append([
            InlineKeyboardButton("📰 Новости",  callback_data=f"news_{ticker}"),
            InlineKeyboardButton("5м",          callback_data=f"analyze_{ticker}_5m"),
            InlineKeyboardButton("15м",         callback_data=f"analyze_{ticker}_15m"),
            InlineKeyboardButton("1ч",          callback_data=f"analyze_{ticker}_1h"),
        ])
        kb.append([
            InlineKeyboardButton("1д контекст",  callback_data=f"analyze_{ticker}_1d"),
            InlineKeyboardButton("➕ Ватчлист",   callback_data=f"wl_add_{ticker}"),
        ])
        sl_tp = result.get("sl_tp", {})
        _div_stop = (bool((result.get("dividend") or {}).get("block"))
                     and "LONG" in result.get("tech_signal", ""))
        if sl_tp and result.get("tech_signal") in ("🟩 LONG", "🟥 SHORT/ВЫХОД") and not _div_stop:
            direction = "LONG" if "LONG" in result["tech_signal"] else "SHORT"
            price = result["price"]
            sl  = sl_tp.get("sl",  0)
            tp1 = sl_tp.get("tp1", 0)
            tp2 = sl_tp.get("tp2", 0)
            tp3 = sl_tp.get("tp3", 0)
            key = _gen_pending_key()
            _cleanup_pending_trades()
            _pending_trades[key] = {
                "ticker": ticker, "direction": direction,
                "entry": price, "sl": sl, "tp1": tp1, "tp2": tp2, "tp3": tp3,
                "ts": time.time()
            }
            kb.append([InlineKeyboardButton(
                f"✅ Войти ({direction})",
                callback_data=f"enter2_{key}"
            )])

    context.chat_data[f"last_analysis_{ticker}"] = {
        "tech_score":    result.get("tech_score", 0),
        "filter_status": result.get("news_ai", {}).get("filter_status", ""),
        "anomaly":       str(result.get("price_anomaly", "")),
        "ai_summary":    result.get("news_ai", {}).get("summary", ""),
        "mtf_trends":    result.get("mtf_trends", {}),
        "htf_trend":     (result.get("htf_trend") or {}).get("trend", ""),
        "imoex_regime":  (result.get("imoex_regime") or {}).get("regime", ""),
    }

    markup = InlineKeyboardMarkup(kb) if kb else None
    try:
        await msg.edit_text(text, parse_mode="HTML", reply_markup=markup)
    except Exception as e:
        logger.warning(f"HTML parse error {ticker}: {e}")
        plain = text.replace("<b>","").replace("</b>","").replace("<i>","").replace("</i>","").replace("<code>","").replace("</code>","")
        await msg.edit_text(plain[:4000], reply_markup=markup)

async def cmd_news(update: Update, context: ContextTypes.DEFAULT_TYPE):
    args = context.args
    ticker = args[0].upper() if args else ""
    sector = ""
    if ticker in MOEX_STOCKS:
        _, _, sector, *_ = MOEX_STOCKS[ticker]
    msg = await update.message.reply_text(f"⏳ Поиск событий по {ticker or 'рынку'}...", parse_mode="HTML")
    if not ticker:
        # раньше /news без тикера искал по пустому слову и всегда отвечал "не обнаружено";
        # теперь показываем главное за сутки из дайджеста (без вызовов ИИ на каждую строку)
        try:
            dg = await build_news_digest(top_n=10)
            top_items = dg["items"][:8]
        except Exception as e:
            logger.warning(f"cmd_news digest: {e}")
            top_items = []
        if top_items:
            out = [f"📰 <b>Главное на рынке за 24 ч</b> (ленты {dg['feeds_ok']}/{dg['feeds_total']})\n"]
            for it in top_items:
                out.append(f"• [{esc(', '.join(it['cats'][:1]) or 'новость')}] <b>{esc(it['title'][:140])}</b>")
                out.append(f"  └ {esc(_src_label(it['source']))}, {_fmt_age(it['age_min'])} назад")
            out.append("\nПо бумаге: /news SBER  |  по сектору с разбором ИИ: /whysector банки  |  все события: /digest")
            await msg.edit_text("\n".join(out)[:3900], parse_mode="HTML", **_no_preview())
            return
    news = await fetch_russian_news(ticker, sector)
    if not news:
        await msg.edit_text("📭 Новостных фактов за последнее время не обнаружено.")
        return
    lines = [f"📰 <b>События рынка - {ticker or 'MOEX'}</b>\n"]
    for it in news[:6]:
        if it.get("story_id"):          # v2: один вердикт на новость (тип, стадия, достоверность, источники) - без отдельного ИИ-вызова
            lines.append(news_item_line(it))
            lines.append(f"  └ {esc(_src_label(it['source']))}")
            lines.append("")
            continue
        sp = "🔵" if it.get("is_specific") else "⚪"
        display_text = news_display_text(it, 120)
        lines.append(f"{sp} <b>{esc(display_text)}</b>")
        lines.append(f"  └ {it['source']} | {it['pub'][:16]}")
        ai = await ai_classify_news_impact(display_text, ticker or "IMOEX")
        s_e = {"позитив": "🟢", "негатив": "🔴", "нейтрально": "⚪"}.get(ai["sentiment"], "⚪")
        lines.append(f"  └ Влияние: {s_e} {ai['sentiment']} ({ai['score']}/10)")
        lines.append("")
    await msg.edit_text("\n".join(lines), parse_mode="HTML")

async def cmd_market(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = await update.message.reply_text("⏳ Загружаю текущую картину рынка...", parse_mode="HTML")
    tasks = [
        fetch_market_news(),
        analyze_stock("SBER", "1h", TRADE_MODES["mid"]),
        analyze_stock("GAZP", "1h", TRADE_MODES["mid"]),
        analyze_stock("LKOH", "1h", TRADE_MODES["mid"]),
    ]
    results = await asyncio.gather(*tasks, return_exceptions=True)
    news = results[0] if not isinstance(results[0], Exception) else []
    stocks = [r for r in results[1:] if not isinstance(r, Exception) and r and "error" not in r]

    lines = ["🏛 <b>MOEX ТЕКУЩИЙ СТАТУС</b>\n"]
    if stocks:
        lines.append("<b>Ведущие инструменты (1h):</b>")
        for s in stocks:
            sig_e = {"🟩 LONG": "🟢", "🟥 SHORT/ВЫХОД": "🔴"}.get(s["tech_signal"], "⚪")
            lines.append(
                f"{sig_e} <b>{s['ticker']}</b> - {fmt_price(s['price'])} ₽  "
                f"Скор: {s['tech_score']} ({s['regime']['label']})"
            )
        lines.append("")
    if news:
        lines.append("<b>Лента новостей:</b>")
        for it in news[:5]:
            lines.append(f"⚪ {esc(news_display_text(it, 100))}")
    await msg.edit_text("\n".join(lines), parse_mode="HTML")

async def _find_futures_figi(ticker: str) -> str | None:
    cache_key = f"fut_figi_{ticker}"
    if cache_key in _cache and time.time() - _cache[cache_key]["ts"] < 86400:
        return _cache[cache_key]["figi"]
    try:
        headers = {"Authorization": f"Bearer {TINKOFF_TOKEN}", "Content-Type": "application/json"}
        timeout = aiohttp.ClientTimeout(total=10)
        connector = aiohttp.TCPConnector(ssl=_TRUSTED_SSL_CTX)
        async with aiohttp.ClientSession(timeout=timeout, connector=connector) as session:
            async with session.post(
                f"{TINKOFF_API}/tinkoff.public.invest.api.contract.v1.InstrumentsService/FindInstrument",
                headers=headers,
                json={"query": ticker, "instrumentKind": "INSTRUMENT_TYPE_FUTURES",
                      "apiTradeAvailableFlag": False},
            ) as r:
                if r.status != 200:
                    return None
                data = await r.json()
                instruments = data.get("instruments", [])
                # Ищем точное совпадение по тикеру
                for inst in instruments:
                    if inst.get("ticker", "").upper() == ticker.upper():
                        figi = inst.get("figi", "") or inst.get("uid", "")
                        if figi:
                            _cache[cache_key] = {"figi": figi, "ts": time.time()}
                            if ticker in FUTURES:
                                old = FUTURES[ticker]
                                FUTURES[ticker] = (figi,) + old[1:]
                            return figi
                # Берём первый результат как fallback
                if instruments:
                    inst = instruments[0]
                    figi = inst.get("figi", "") or inst.get("uid", "")
                    if figi:
                        _cache[cache_key] = {"figi": figi, "ts": time.time()}
                        if ticker in FUTURES:
                            old = FUTURES[ticker]
                            FUTURES[ticker] = (figi,) + old[1:]
                        return figi
    except Exception as e:
        logger.warning(f"FindInstrument {ticker}: {e}")
    return None

async def analyze_futures(code: str, tf: str = "15m", mode_cfg: dict = None) -> dict:
    if mode_cfg is None:
        mode_cfg = TRADE_MODES[get_scan_mode()]
    code = code.upper()
    
    # ИСПРАВЛЕНИЕ: Поддержка как полного тикера (SiM6), так и базового (SiU6 или Si)
    info = FUTURES.get(code)
    if not info:
        # Пробуем найти по базовому коду (без месяца)
        base = ''.join(c for c in code if c.isalpha())
        matching = [k for k in FUTURES if k.startswith(base)]
        if matching:
            info = FUTURES[matching[0]]
            logger.info(f"analyze_futures: {code} не найден, использован {matching[0]}")
            code = matching[0]  # 🟢 иначе df_c.attrs["ticker"] ниже получит нераспознанный сокращённый код
        else:
            return {"error": f"Фьючерс {code} не найден. /futures_list - список доступных"}

    figi, name, category, tick, lot = info

    if not figi or _is_placeholder_figi(figi):
        found_figi = await _find_futures_figi(code)
        if found_figi:
            figi = found_figi
        else:
            return {
                "error": f"FIGI для {code} не найден.\nЗапусти /update_figi для обновления базы."
            }

    interval, _, limit = TF_MAP.get(tf, TF_MAP["15m"])
    df = await fetch_candles_tinkoff(figi, interval, limit)

    if df is None or len(df) < 20:
        return {"error": f"Недостаточно данных для {code} [{tf}].\nВозможно неверный FIGI - запусти /update_figi"}

    df = calculate_indicators(df)
    _tf_min = TF_MAP.get(tf, TF_MAP["15m"])[1]
    df_c = _drop_forming_candle(df, _tf_min)          # v46: раньше слепое iloc[:-1] выбрасывало только что закрытую свечу (сигнал на 15 мин позже)
    try:                                              # v46: контракт завис / не торгуется / устаревшие данные
        _ts = pd.Timestamp(df_c["timestamp"].iloc[-1])
        _ts = _ts.tz_localize("UTC") if _ts.tzinfo is None else _ts
        _age = (pd.Timestamp.now(tz="UTC") - (_ts + pd.Timedelta(minutes=_tf_min))).total_seconds() / 60
        if get_session_phase().get("trade") and _age > max(45, _tf_min * 3):
            return {"error": f"Устаревшие данные по {code}: последняя закрытая свеча {_age:.0f} мин назад"}
    except Exception:
        pass
    # 🟢 Раньше здесь не проставлялся df_c.attrs["ticker"] - compute_tech_score
    # внутри вызывает get_instrument_profile(df.attrs.get("ticker", "")), и
    # для ВСЕХ фьючерсов без этой метки ticker был пустой строкой -> все
    # контракты без разбора попадали в DEFAULT_TIER3_PROFILE (самый мягкий
    # порог по тренду: 55 против 65 у голубых фишек), что и объясняло явный
    # перекос "гора сигналов по фьючам, ноль по акциям".
    df_c.attrs["ticker"] = code
    price = float(df_c["close"].iloc[-1])
    atr   = float(df_c["atr"].dropna().iloc[-1]) if "atr" in df_c.columns else price * 0.01
    regime = detect_market_regime(df_c)

    htf_trend = {}
    base_ticker = FUTURES_BASE_ASSET.get(code)
    if base_ticker and base_ticker in MOEX_STOCKS:
        base_figi = MOEX_STOCKS[base_ticker][0]
        try:
            htf_trend = await get_htf_trend(base_ticker, base_figi, tf)
        except Exception:
            htf_trend = {}

    tech_signal, tech_score, tech_reasons, _gates = compute_tech_score(
        df_c, mode_cfg, htf_trend=htf_trend)
    supports, resistances = find_support_resistance(df_c, price, tf)
    _fs = get_bot_settings()
    sl_tp = calculate_sl_tp_stocks(tech_signal, price, atr, supports, resistances, tick_size=tick,
                                   min_risk_pct=float(_fs.get("fut_sl_min_risk_pct", 0.3)), max_risk_pct=float(_fs.get("fut_sl_max_risk_pct", 1.2)))

    return {
        "ticker":        code,
        "name":          name,
        "sector":        category,
        "tf":            tf,
        "price":         price,
        "atr":           round(atr, 4),
        "atr_pct":       round(atr / price * 100, 2) if price else 0,
        "tech_signal":   tech_signal,
        "tech_score":    tech_score,
        "tech_reasons":  tech_reasons,
        "regime":        regime,
        "sl_tp":         sl_tp,
        "supports":      supports,
        "resistances":   resistances,
        "candle":        detect_candle_pattern(df_c),
        "rsi_div":       "",
        "vol_ratio":     round(_safe_vol_ratio(df_c["vol_ratio"].iloc[-1]), 2),
        
        "news_items":    [],
        "imoex_regime":  None,
        "htf_trend":     htf_trend,
        "pd_levels":     {},
        "pd_level_name": "",
        "pd_level_dist": 0.0,
        "macd_div":      "",
        "session":       get_session_phase(),
        "time_warning":  "",
        "calendar":      {"block": False, "warning": "", "events": [], "score_penalty": 0},
        "candle_progress_pct":  0.0,
        "candle_progress_note": "",
        "daily_atr_progress_pct":  0.0,
        "daily_atr_progress_note": "",
        "news_ai":       {"filter_status": "NO_SIGNAL", "event_weight": 0,
                          "confirmed": tech_signal, "summary": "",
                          "blocking": [], "underreaction": False,
                          "sentiment": "нейтрально", "score": 0,
                          "fact_events": [], "opinions_skipped": 0},
        "final_signal":  tech_signal,
        "is_futures":    True,
        "tick_size":     tick,
        "lot_value":     lot,
    }

async def cmd_futures(update: Update, context: ContextTypes.DEFAULT_TYPE):
    args = context.args
    if not args:
        await cmd_futures_list(update, context)
        return

    chat_id = update.effective_chat.id
    code = args[0].upper()
    tf   = args[1].lower() if len(args) > 1 else get_user_state(chat_id)["tf"]
    if tf not in TF_MAP:
        tf = "15m"

    msg = await update.message.reply_text(
        f"⏳ Анализирую фьючерс <b>{esc(code)}</b> [{tf}]...", parse_mode="HTML")
    mode_cfg = TRADE_MODES[get_user_state(chat_id)["mode"]]
    result = await analyze_futures(code, tf, mode_cfg)
    text   = format_analysis(result)

    kb = []
    if "error" not in result:
        kb.append([
            InlineKeyboardButton("5м",  callback_data=f"fut_{code}_5m"),
            InlineKeyboardButton("15м", callback_data=f"fut_{code}_15m"),
            InlineKeyboardButton("1ч",  callback_data=f"fut_{code}_1h"),
        ])
        sl_tp = result.get("sl_tp", {})
        if sl_tp and result.get("tech_signal") in ("🟩 LONG", "🟥 SHORT/ВЫХОД"):
            direction = "LONG" if "LONG" in result["tech_signal"] else "SHORT"
            p  = result["price"]
            sl = sl_tp.get("sl", 0)
            t1 = sl_tp.get("tp1", 0)
            t2 = sl_tp.get("tp2", 0)
            t3 = sl_tp.get("tp3", 0)
            
            key = _gen_pending_key()
            _cleanup_pending_trades()
            _pending_trades[key] = {"ticker": code, "direction": direction,
                                    "entry": p, "sl": sl, "tp1": t1, "tp2": t2, "tp3": t3,
                                    "ts": time.time()}
            kb.append([InlineKeyboardButton(
                f"✅ Войти ({direction})",
                callback_data=f"enter2_{key}"
            )])

    await msg.edit_text(text, parse_mode="HTML",
                        reply_markup=InlineKeyboardMarkup(kb) if kb else None)

async def cmd_futures_list(update: Update, context: ContextTypes.DEFAULT_TYPE):
    cats: dict[str, list] = {}
    for code, (_, name, cat, tick, _) in FUTURES.items():
        cats.setdefault(cat, []).append(f"<code>{code}</code> - {name}")
    lines = ["📋 <b>Доступные фьючерсы FORTS</b>\n"]
    cat_labels = {"валюта": "💵 Валюта", "индекс": "📈 Индексы",
                  "товар": "🛢 Товары", "акция": "📊 Акционные"}
    for cat, items in cats.items():
        lines.append(f"\n<b>{cat_labels.get(cat, cat)}</b>")
        lines.extend(items)
    lines += [
        "",
        "Анализ: /futures CODE [tf]",
        "Пример: /futures SiM6 15m",
        "Сканер: /scan_futures",
        "Добавить в сканер: /fadd CODE",
    ]
    await update.message.reply_text("\n".join(lines), parse_mode="HTML")

async def cmd_scan_futures(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id  = update.effective_chat.id
    mode_cfg = TRADE_MODES[get_user_state(chat_id)["mode"]]
    tf       = get_user_state(chat_id)["tf"]
    wl       = load_futures_watchlist()

    if not wl:
        await update.message.reply_text(
            "📭 Фьючерсный ватчлист пуст.\n/fadd CODE - добавить\n/futures_list - список")
        return

    msg = await update.message.reply_text(
        f"🔍 Сканирую {len(wl)} фьючерсов [{tf}]...", parse_mode="HTML")

    long_sigs, short_sigs, watch_sigs = [], [], []
    for i in range(0, len(wl), 4):
        batch = wl[i:i+4]
        tasks = [analyze_futures(c, tf, mode_cfg) for c in batch]
        results = await asyncio.gather(*tasks, return_exceptions=True)
        for r in results:
            if isinstance(r, Exception) or not r or "error" in r:
                continue
            sig = r["tech_signal"]
            if sig == "🟩 LONG":      long_sigs.append(r)
            elif sig == "🟥 SHORT/ВЫХОД": short_sigs.append(r)
            elif r["tech_score"] >= 52:   watch_sigs.append(r)
        await asyncio.sleep(0.3)

    long_sigs.sort(key=lambda x: -x["tech_score"])
    short_sigs.sort(key=lambda x: -x["tech_score"])
    ts = msk_now().strftime("%d.%m.%Y %H:%M")

    if not long_sigs and not short_sigs:
        await msg.edit_text(
            f"😶 Сигналов по фьючерсам нет [{tf}]\n<i>{ts}</i>", parse_mode="HTML")
        return

    lines = [f"🔍 <b>СКАНЕР ФЬЮЧЕРСОВ FORTS</b> | {tf}", f"<i>{ts}</i>", ""]
    for sig_list, label in [(long_sigs, "🟩 ПОКУПКА"), (short_sigs, "🟥 ПРОДАЖА")]:
        if sig_list:
            lines.append(f"<b>{label}:</b>")
            for s in sig_list[:5]:
                lines.append(
                    f"<b>{esc(fut_label(s['ticker']))}</b> - {esc(s['name'])}\n"
                    f" 💰 {fmt_price(s['price'])} | Скор: {s['tech_score']}/100\n"
                    f" ⚙️ {esc(s['tech_reasons'][0] if s['tech_reasons'] else '-')}"
                )
                lines.append("")
    if watch_sigs:
        lines.append("👀 <b>На радаре:</b>")
        for s in watch_sigs[:3]:
            lines.append(f" <b>{esc(s['ticker'])}</b> {fmt_price(s['price'])} Скор:{s['tech_score']}")

    kb  = []
    for s in (long_sigs + short_sigs):  
        sl_tp     = s.get("sl_tp", {})
        direction = "LONG" if "LONG" in s["tech_signal"] else "SHORT"
        row = [InlineKeyboardButton(f"📊 {s['ticker']}", callback_data=f"fut_{s['ticker']}_{tf}")]
        if sl_tp and sl_tp.get("sl"):
            p  = s["price"]; sl = sl_tp.get("sl",0)
            t1 = sl_tp.get("tp1",0); t2 = sl_tp.get("tp2",0); t3 = sl_tp.get("tp3",0)
            
            key = _gen_pending_key()
            _cleanup_pending_trades()
            _pending_trades[key] = {"ticker": s["ticker"], "direction": direction,
                                    "entry": p, "sl": sl, "tp1": t1, "tp2": t2, "tp3": t3,
                                    "ts": time.time()}
            row.append(InlineKeyboardButton(
                f"✅ Войти {direction}",
                callback_data=f"enter2_{key}"
            ))
        kb.append(row)
    await msg.edit_text("\n".join(lines), parse_mode="HTML",
                        reply_markup=InlineKeyboardMarkup(kb) if kb else None)

@admin_only
async def cmd_fadd(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("Использование: /fadd CODE\nПример: /fadd SiM6")
        return
    code = context.args[0].upper()
    if code not in FUTURES:
        similar = [c for c in FUTURES if c[:2] == code[:2]]
        hint = f" Похожие: {', '.join(similar[:4])}" if similar else ""
        await update.message.reply_text(f"❌ {esc(code)} не найден.{hint}\n/futures_list")
        return
    wl = load_futures_watchlist()
    if code in wl:
        await update.message.reply_text(f"ℹ️ {code} уже в ватчлисте.")
        return
    wl.append(code)
    save_futures_watchlist(wl)
    _, name, cat, _, _ = FUTURES[code]
    await update.message.reply_text(
        f"✅ <b>{code}</b> ({name}) добавлен в фьючерсный ватчлист.\nВсего: {len(wl)}",
        parse_mode="HTML")

@admin_only
async def cmd_fremove(update: Update, context: ContextTypes.DEFAULT_TYPE):
    if not context.args:
        await update.message.reply_text("Использование: /fremove CODE")
        return
    code = context.args[0].upper()
    wl = load_futures_watchlist()
    if code not in wl:
        await update.message.reply_text(f"ℹ️ {code} не найден в ватчлисте.")
        return
    wl.remove(code)
    save_futures_watchlist(wl)
    await update.message.reply_text(f"🗑 {code} удалён. Осталось: {len(wl)}")

PUMP_DUMP_CONFIG = {
    "15m": {"threshold_pct": 3.0,  "lookback": 3, "vol_mult": 2.5,
            "sl_pct": 1.2, "tp1_pct": 2.5, "tp2_pct": 4.0, "tp3_pct": 6.0},
    "5m":  {"threshold_pct": 3.5,  "lookback": 4, "vol_mult": 3.0,
            "sl_pct": 0.8, "tp1_pct": 1.8, "tp2_pct": 3.0, "tp3_pct": 4.5},
    "1h":  {"threshold_pct": 7.0,  "lookback": 2, "vol_mult": 2.0,
            "sl_pct": 2.0, "tp1_pct": 3.5, "tp2_pct": 6.0, "tp3_pct": 9.0},
}

def detect_price_anomaly(df: pd.DataFrame, tf: str = "15m") -> dict | None:
    """
    Ищет аномальное движение цены за последние 2-3 свечи.
    В отличие от detect_pump_dump (порог 3%), ловит движения от 0.8%.
    Используется как триггер для поиска объясняющей новости в e-disclosure.

    Возвращает dict с описанием аномалии или None если всё в норме.
    """
    if len(df) < 20:
        return None

    min_pct = {"5m": 0.6, "15m": 0.8, "1h": 1.2, "4h": 1.8, "1d": 2.5}.get(tf, 0.8)
    min_vol = 2.0   

    recent   = df.tail(3)       
    baseline = df.tail(30).head(27)  

    price_now   = float(recent["close"].iloc[-1])
    price_start = float(recent["close"].iloc[0])
    pct_change  = (price_now - price_start) / price_start * 100

    avg_vol = float(baseline["volume"].mean()) if len(baseline) > 0 else 0
    cur_vol = float(recent["volume"].sum())
    vol_ratio = cur_vol / avg_vol if avg_vol > 0 else 0

    if abs(pct_change) < min_pct:
        return None
    if vol_ratio < min_vol:
        return None

    direction = "вверх" if pct_change > 0 else "вниз"
    urgency   = "высокая" if vol_ratio >= 3.5 else ("средняя" if vol_ratio >= 2.5 else "низкая")

    return {
        "pct_change": round(pct_change, 2),
        "vol_ratio":  round(vol_ratio, 1),
        "direction":  direction,
        "urgency":    urgency,
        "is_up":      pct_change > 0,
        "candles":    3,
        "description": (
            f"Цена {'выросла' if pct_change > 0 else 'упала'} на "
            f"{abs(pct_change):.1f}% за 3 свечи при объёме x{vol_ratio:.1f} от нормы"
        ),
    }

def detect_pump_dump(df: pd.DataFrame, tf: str = "15m") -> dict | None:
    cfg = PUMP_DUMP_CONFIG.get(tf, PUMP_DUMP_CONFIG["15m"])
    threshold = cfg["threshold_pct"]
    lookback  = cfg["lookback"]
    
    vol_ratio_setting = get_bot_settings()["pump_dump_vol_ratio"]
    vol_mult = cfg["vol_mult"] * (vol_ratio_setting / 3.0)

    if len(df) < lookback + 10:
        return None

    recent   = df.tail(lookback + 1)
    baseline = df.tail(30).head(30 - lookback)

    price_now   = float(recent["close"].iloc[-1])
    price_start = float(recent["close"].iloc[0])
    pct_change  = (price_now - price_start) / price_start * 100

    avg_vol = float(baseline["volume"].mean()) if len(baseline) > 0 else 0
    cur_vol = float(recent["volume"].sum())
    vol_ratio = cur_vol / avg_vol if avg_vol > 0 else 0

    if abs(pct_change) < threshold or vol_ratio < vol_mult:
        return None

    is_pump = pct_change > 0
    signal_type = "PUMP" if is_pump else "DUMP"
    trade_direction = "SHORT" if is_pump else "LONG"

    entry = price_now
    _dec = max(4, 3 - int(math.floor(math.log10(max(entry, 1e-9)))))     # v48: знаков по величине цены
    if is_pump:
        sl  = round(entry * (1 + cfg["sl_pct"] / 100), _dec)
        tp1 = round(entry * (1 - cfg["tp1_pct"] / 100), _dec)
        tp2 = round(entry * (1 - cfg["tp2_pct"] / 100), _dec)
        tp3 = round(entry * (1 - cfg["tp3_pct"] / 100), _dec)
    else:
        sl  = round(entry * (1 - cfg["sl_pct"] / 100), _dec)
        tp1 = round(entry * (1 + cfg["tp1_pct"] / 100), _dec)
        tp2 = round(entry * (1 + cfg["tp2_pct"] / 100), _dec)
        tp3 = round(entry * (1 + cfg["tp3_pct"] / 100), _dec)

    strength = min(100, int(
        (abs(pct_change) / threshold * 40) +
        (min(vol_ratio, 5) / 5 * 40) +
        (20 if abs(pct_change) > threshold * 1.5 else 0)
    ))

    return {
        "type":       signal_type,
        "direction":  trade_direction,
        "pct_change": round(pct_change, 2),
        "vol_ratio":  round(vol_ratio, 1),
        "strength":   strength,
        "entry":      entry,
        "sl":         sl,
        "tp1":        tp1,
        "tp2":        tp2,
        "tp3":        tp3,
        "candles":    lookback,
    }

_pd_sent: dict[str, float] = {}

async def _scan_pump_dump(tickers: list[str], tf: str,
                          is_futures: bool = False) -> list[dict]:
    results = []
    now = time.time()

    for i in range(0, len(tickers), 6):
        batch = tickers[i:i+6]
        tasks = []
        for code in batch:
            if is_futures:
                info = FUTURES.get(code)
                if info:
                    figi = info[0]
                    # Пропускаем placeholder-FIGI (не заменились при старте)
                    if not figi or _is_placeholder_figi(figi):
                        logger.debug(f"_scan_pump_dump: skip {code} placeholder FIGI {figi}")
                        continue
                    tasks.append((code, info[1], fetch_candles_tinkoff(
                        figi, TF_MAP[tf][0], 50)))
            else:
                info = MOEX_STOCKS.get(code)
                if info:
                    figi = info[0]
                    tasks.append((code, info[1], fetch_candles_tinkoff(
                        figi, TF_MAP[tf][0], 50)))

        fetched = await asyncio.gather(*[t[2] for t in tasks], return_exceptions=True)

        for (code, name, _), df in zip(tasks, fetched):
            if isinstance(df, Exception) or df is None or len(df) < 20:
                continue

            pd_signal = detect_pump_dump(df, tf)
            if not pd_signal:
                continue

            last_sent = _pd_sent.get(f"pd_{code}", 0)
            if now - last_sent < 1800:
                continue

            _pd_sent[f"pd_{code}"] = now
            results.append({
                **pd_signal,
                "ticker":      code,
                "name":        name,
                "tf":          tf,
                "is_futures":  is_futures,
            })

        await asyncio.sleep(0.3)

    return results

def format_pump_dump_alert(s: dict) -> str:
    t         = s["ticker"]
    name      = s["name"]
    sig_type  = s["type"]
    direction = s["direction"]
    pct       = s["pct_change"]
    vol_r     = s["vol_ratio"]
    strength  = s["strength"]
    entry     = s["entry"]
    sl        = s["sl"]
    tp1, tp2, tp3 = s["tp1"], s["tp2"], s["tp3"]
    tf        = s["tf"]

    type_e  = "🚀" if sig_type == "PUMP" else "💥"
    dir_e   = "🟥 SHORT" if direction == "SHORT" else "🟩 LONG"
    fut_tag = " [фьюч]" if s.get("is_futures") else ""

    sl_pct  = abs(entry - sl) / entry * 100
    rr      = abs(entry - tp2) / abs(entry - sl) if abs(entry - sl) > 0 else 0

    return (
        f"{type_e} <b>{sig_type} ДЕТЕКТОР - {esc(t)}{fut_tag}</b>\n"
        f"{esc(name)} | {tf}\n\n"
        f"📊 Движение: <b>{pct:+.1f}%</b> за {s['candles']} свечи | Объём: x{vol_r:.1f}\n"
        f"💪 Сила сигнала: {strength}/100\n\n"
        f"<b>Сигнал: {dir_e}</b> (контртренд)\n"
        f"Вход: {fmt_price(entry)}\n"
        f"SL: {fmt_price(sl)}  ({sl_pct:.1f}%)\n"
        f"TP1: {fmt_price(tp1)}  ({abs(entry-tp1)/entry*100:.1f}%)\n"
        f"TP2: {fmt_price(tp2)}  ({abs(entry-tp2)/entry*100:.1f}%)  R/R {rr:.1f}\n"
        f"TP3: {fmt_price(tp3)}  ({abs(entry-tp3)/entry*100:.1f}%)\n\n"
        f"<i>⚠️ Контртренд - высокий риск. Используй строгий SL.</i>"
    )

@admin_only
async def cmd_fadd_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    wl = load_futures_watchlist()
    added, skipped = [], []
    for code in FUTURES:
        if code not in wl:
            wl.append(code)
            added.append(code)
        else:
            skipped.append(code)
    save_futures_watchlist(wl)
    await update.message.reply_text(
        f"✅ Добавлено: {len(added)}\n"
        f"ℹ️ Уже были: {len(skipped)}\n"
        f"📋 Итого в ватчлисте: {len(wl)} фьючерсов\n\n"
        f"Запустить сканер: /scan_futures",
        parse_mode="HTML")

async def cmd_pump_dump(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    args = context.args
    mode = args[0].lower() if args else "all"
    tf   = get_user_state(chat_id)["tf"]

    msg = await update.message.reply_text(
        f"🔍 Ищу памп/дамп [{tf}]...", parse_mode="HTML")

    results = []
    if mode in ("all", "stocks"):
        wl = load_watchlist()
        results += await _scan_pump_dump(wl, tf, is_futures=False)
    if mode in ("all", "futures"):
        fwl = load_futures_watchlist()
        results += await _scan_pump_dump(fwl, tf, is_futures=True)

    if not results:
        await msg.edit_text(
            f"😶 Памп/дамп сигналов не найдено [{tf}]\n"
            f"Порог: {PUMP_DUMP_CONFIG.get(tf, PUMP_DUMP_CONFIG['15m'])['threshold_pct']}% "
            f"за {PUMP_DUMP_CONFIG.get(tf, PUMP_DUMP_CONFIG['15m'])['lookback']} свечи")
        return

    results.sort(key=lambda x: -x["strength"])
    lines = [f"{'🚀' if r['type']=='PUMP' else '💥'} <b>ПАМП/ДАМП [{tf}]</b>  "
             f"{msk_now().strftime('%H:%M')}", ""]
    for r in results[:5]:
        lines.append(format_pump_dump_alert(r))
        lines.append("")

    kb = []
    for r in results:  
        
        key = _gen_pending_key()
        _cleanup_pending_trades()
        _pending_trades[key] = {"ticker": r["ticker"], "direction": r["direction"],
                                "entry": r["entry"], "sl": r["sl"],
                                "tp1": r["tp1"], "tp2": r["tp2"], "tp3": r["tp3"],
                                "ts": time.time()}
        kb.append([InlineKeyboardButton(
            f"✅ Войти {r['ticker']} {r['direction']}",
            callback_data=f"enter2_{key}"
        )])

    await msg.edit_text("\n".join(lines), parse_mode="HTML",
                        reply_markup=InlineKeyboardMarkup(kb) if kb else None)

async def run_pump_dump_broadcast(app, tf: str = "15m"):
    wl  = load_watchlist()
    fwl = load_futures_watchlist()
    all_results = (
        await _scan_pump_dump(wl,  tf, is_futures=False) +
        await _scan_pump_dump(fwl, tf, is_futures=True)
    )
    if not all_results:
        return
    all_results.sort(key=lambda x: -x["strength"])
    for r in all_results[:3]:
        text = format_pump_dump_alert(r)
        for chat_id in SCANNER_CHAT_IDS:
            try:
                await app.bot.send_message(chat_id, text, parse_mode="HTML")
            except Exception as e:
                logger.warning(f"PD broadcast {chat_id}: {e}")

async def cmd_calendar(update: Update, context: ContextTypes.DEFAULT_TYPE):
    args = context.args
    if args and args[0].lower() == "update":
        msg = await update.message.reply_text("⏳ Обновляю календарь...", parse_mode="HTML")
        try:
            moex_ev = await fetch_moex_dividends()
            cbr_ev  = get_cbr_dates_2026()
            existing = [e for e in load_calendar_events() if e.get("source") == "manual"]
            save_calendar_events(existing + moex_ev + cbr_ev)
            await msg.edit_text(
                f"✅ Календарь обновлён\n"
                f"📅 Отсечки MOEX: {len(moex_ev)}\n"
                f"🏦 Заседания ЦБ: {len(cbr_ev)}\n\n"
                f"Смотреть: /calendar",
                parse_mode="HTML")
        except Exception as e:
            await msg.edit_text(f"❌ Ошибка: {esc(str(e))}")
        return

    upcoming = get_upcoming_events(hours_ahead=72)
    all_ev   = load_calendar_events()

    if not all_ev:
        await update.message.reply_text(
            "📭 Календарь пуст.\n\n"
            "/calendar update - загрузить события с MOEX и ЦБ\n"
            "/calendar_add - добавить вручную",
            parse_mode="HTML")
        return

    lines = ["📅 <b>ЭКОНОМИЧЕСКИЙ КАЛЕНДАРЬ</b>\n"]

    if upcoming:
        lines.append("<b>🔔 Ближайшие (до 72ч):</b>")
        for ev in upcoming[:8]:
            h      = ev["hours_ahead"]
            imp_e  = {"critical": "🔴", "high": "🟠", "medium": "🟡", "low": "⚪"}.get(ev.get("impact", "low"), "⚪")
            t_str  = (f"{abs(h)*60:.0f}м назад" if h < 0 else
                      f"через {h*60:.0f} мин ⚡" if h < 1 else
                      f"через {h:.1f} ч" if h < 24 else f"через {h/24:.1f} дн")
            tk_str = f" [{', '.join(ev['tickers'][:3])}]" if ev.get("tickers") else ""
            lines.append(f"{imp_e} {esc(ev['name'])}{tk_str} - {t_str}")

    upcoming_keys = {(e.get("name"), e.get("datetime_utc")) for e in upcoming}
    future = [e for e in all_ev
              if (e.get("name"), e.get("datetime_utc")) not in upcoming_keys
              and e.get("datetime_utc", "") > datetime.now(timezone.utc).isoformat()]
    if future:
        lines.append("\n<b>📋 Далее:</b>")
        for ev in future[:5]:
            try:
                dt = datetime.fromisoformat(ev["datetime_utc"])
                dt_msk = dt.astimezone(timezone(timedelta(hours=3))).strftime("%d.%m %H:%M МСК")
            except Exception:
                dt_msk = ""
            imp_e = {"critical": "🔴", "high": "🟠", "medium": "🟡", "low": "⚪"}.get(ev.get("impact","low"), "⚪")
            lines.append(f"{imp_e} {esc(ev['name'])} - {dt_msk}")

    lines.append("\n<i>Обновить: /calendar update | Добавить: /calendar_add</i>")
    await update.message.reply_text("\n".join(lines), parse_mode="HTML")

@admin_only
async def cmd_calendar_add(update: Update, context: ContextTypes.DEFAULT_TYPE):
    args = context.args
    if len(args) < 3:
        await update.message.reply_text(
            "Формат:\n<code>/calendar_add ГГГГ-ММ-ДД ЧЧ:ММ Название [ТИКЕР] [high/medium/low]</code>\n\n"
            "Пример:\n<code>/calendar_add 2026-06-10 11:00 Отчёт_SBER_МСФО SBER high</code>",
            parse_mode="HTML")
        return
    try:
        name   = args[2].replace("_", " ")
        ticker = args[3].upper() if len(args) > 3 else ""
        impact = args[4].lower() if len(args) > 4 and args[4] in ("critical","high","medium","low") else "medium"
        dt_msk = datetime.strptime(f"{args[0]} {args[1]}", "%Y-%m-%d %H:%M")
        dt_utc = dt_msk.replace(tzinfo=timezone(timedelta(hours=3)))
        event  = {
            "name": name, "datetime_utc": dt_utc.isoformat(),
            "impact": impact, "tickers": [ticker] if ticker else [],
            "type": "manual", "source": "manual",
        }
        evs = load_calendar_events()
        evs.append(event)
        save_calendar_events(evs)
        imp_e = {"critical": "🔴", "high": "🟠", "medium": "🟡", "low": "⚪"}.get(impact, "⚪")
        await update.message.reply_text(
            f"✅ Добавлено:\n{imp_e} <b>{esc(name)}</b>\n"
            f"📅 {args[0]} {args[1]} МСК\n"
            f"Тикер: {esc(ticker) if ticker else 'весь рынок'}  Импакт: {impact}",
            parse_mode="HTML")
    except Exception as e:
        await update.message.reply_text(f"❌ {esc(str(e))}")

@admin_only
async def cmd_update_figi(update: Update, context: ContextTypes.DEFAULT_TYPE):
    msg = await update.message.reply_text("⏳ Обновление базы FIGI...")
    count, err, updated_list, not_found_list, fut_count = await update_figi_data()
    if err:
        await msg.edit_text(f"❌ Ошибка обновления: {err}")
    else:
        lines = [f"✅ База FIGI обновлена."]
        lines.append(f"📈 Акции: обновлено {len(updated_list)}, фьючерсы: {fut_count}")
        if not_found_list:
            lines.append(f"❌ Не найдены ({len(not_found_list)}): {', '.join(not_found_list)}")
            lines.append("💡 Попробуй добавить алиас в TICKER_ALIASES в коде бота")
        if updated_list:
            lines.append(f"✅ Обновлены: {', '.join(updated_list[:20])}{'...' if len(updated_list) > 20 else ''}")
        # Очистка ватчлиста от мёртвых тикеров
        wl = load_watchlist()
        dead = [t for t in wl if t not in MOEX_STOCKS and t not in FUTURES]
        if dead:
            wl = [t for t in wl if t in MOEX_STOCKS or t in FUTURES]
            save_watchlist(wl)
            lines.append(f"\n🧹 Из ватчлиста удалены мёртвые тикеры: {', '.join(dead)}")
            lines.append("↔️ Они больше не будут мешать сканированию.")
        await msg.edit_text("\n".join(lines))

@admin_only
async def cmd_open_trade(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    args = context.args
    if len(args) < 7:
        await update.message.reply_text(
            "📝 <b>Открыть сделку вручную:</b>\n"
            "<code>/open_trade TICKER LONG/SHORT ENTRY SL TP1 TP2 TP3</code>",
            parse_mode="HTML")
        return
    try:
        ticker    = normalize_ticker(args[0])
        direction = args[1].upper()
        entry     = float(args[2])
        sl        = float(args[3])
        tp1       = float(args[4])
        tp2       = float(args[5])
        tp3       = float(args[6])
    except (ValueError, IndexError):
        await update.message.reply_text("❌ Неверный формат чисел.")
        return

    if ticker not in MOEX_STOCKS:
        await update.message.reply_text(f"❌ Тикер {esc(ticker)} не найден.")
        return
    if direction not in ("LONG", "SHORT"):
        await update.message.reply_text("❌ Направление должно быть LONG или SHORT.")
        return

    # 📐 СТРОГАЯ ВАЛИДАЦИЯ ПОРЯДКА ЦЕН
    if direction == "LONG":
        if not (sl < entry < tp1 < tp2 < tp3):
            await update.message.reply_text("❌ Для LONG порядок цен должен быть: SL < Entry < TP1 < TP2 < TP3")
            return
    else:
        if not (sl > entry > tp1 > tp2 > tp3):
            await update.message.reply_text("❌ Для SHORT порядок цен должен быть: SL > Entry > TP1 > TP2 > TP3")
            return

    tf = get_user_state(chat_id)["tf"]
    try:
        trade_id = await open_trade_safe(ticker, direction, entry, sl, tp1, tp2, tp3, chat_id, tf)
    except ValueError as e:
        await update.message.reply_text(f"❌ Не удалось открыть сделку: {e}")
        return

    risk_pct = abs(entry - sl) / entry * 100
    direction_e = "🟩 LONG" if direction == "LONG" else "🟥 SHORT"

    await update.message.reply_text(
        f"✅ <b>Сделка открыта и добавлена в атомарный мониторинг!</b>\n\n"
        f"<b>{esc(ticker)}</b> {direction_e}\n"
        f"Вход: {fmt_price(entry)} ₽ | Риск: {risk_pct:.1f}%\n"
        f"SL: {fmt_price(sl)} ₽ | TP1: {fmt_price(tp1)} ₽ | TP2: {fmt_price(tp2)} ₽ | TP3: {fmt_price(tp3)} ₽",
        parse_mode="HTML"
)

@admin_only
async def cmd_close_trade(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    args = context.args
    if not args:
        await update.message.reply_text(
            "Использование:\n/close_trade SBER - закрыть по тикеру\n/close_trade ALL - закрыть все")
        return

    trades = load_trades()
    target = normalize_ticker(args[0].upper())

    if target == "ALL":
        open_ids = [k for k, v in trades.items() if v["status"] in ("open", "tp1_hit", "tp2_hit")]
        if not open_ids:
            await update.message.reply_text("📭 Нет открытых сделок.")
            return
        for tid in open_ids:
            tk = trades[tid]["ticker"]
            figi = MOEX_STOCKS.get(tk, ("",))[0]
            price = await fetch_last_price_tinkoff(figi) if figi else None
            if not price:
                df_c = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_5_MIN", 5) if figi else None
                price = float(df_c["close"].iloc[-1]) if df_c is not None and len(df_c) > 0 else trades[tid]["entry"]
            await close_trade_safe(tid, "manual", price)
        await update.message.reply_text(f"✅ Закрыто сделок: {len(open_ids)}")
        return

    found = [(k, v) for k, v in trades.items()
             if normalize_ticker(v["ticker"]) == target and v["status"] in ("open", "tp1_hit", "tp2_hit")]
    if not found:
        await update.message.reply_text(f"ℹ️ Нет открытых сделок по {esc(target)}.")
        return

    trade_id, t = found[0]
    tk = t["ticker"]
    figi = MOEX_STOCKS.get(tk, ("",))[0]
    
    # ИСПРАВЛЕНИЕ: Многоуровневое получение реальной текущей цены рынка
    price = await fetch_last_price_tinkoff(figi) if figi else None
    if not price and figi:
        df_c = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_5_MIN", 5)
        if df_c is not None and len(df_c) > 0:
            price = float(df_c["close"].iloc[-1])
    if not price:
        df_moex = await fetch_candles_moex(tk, "CANDLE_INTERVAL_1_MIN", 5)      # запасная цена (ISS, задержка ~15 мин)
        if df_moex is not None and len(df_moex) > 0:
            price = float(df_moex["close"].iloc[-1])
    if not price:
        price = t["entry"]

    closed = await close_trade_safe(trade_id, "manual", price)
    pnl = trade_pnl(closed) if closed else 0
    pnl_e = "📈" if pnl >= 0 else "📉"

    await update.message.reply_text(
        f"🔒 <b>Сделка {esc(tk)} закрыта вручную</b>\n"
        f"Цена закрытия: <b>{fmt_price(price)} ₽</b>\n"
        f"{pnl_e} Результат: <b>{pnl:+.2f}%</b>",
        parse_mode="HTML")

async def _show_trades_history(update: Update, trades: dict):
    """Полный архив закрытых сделок с постраничным выводом."""
    closed = sorted(
        [v for v in trades.values() if v.get("status") == "closed"],
        key=lambda x: x.get("closed_at", ""), reverse=True
    )
    if not closed:
        await update.message.reply_text("📭 Закрытых сделок нет.")
        return

    total_pnl = sum(trade_pnl(t) for t in closed)
    wins  = sum(1 for t in closed if trade_pnl(t) > 0)
    total = len(closed)

    lines = [
        f"📋 <b>Полный архив сделок</b> ({total} шт.)",
        f"Итого P&L: <b>{total_pnl:+.2f}%</b>  Винрейт: <b>{wins/total*100:.0f}%</b>",
        "",
    ]
    for t in closed[:20]:
        pnl    = trade_pnl(t)
        pnl_e  = "📈" if pnl >= 0 else "📉"
        reason = close_reason_label(trade_close_reason(t))
        ts_score  = t.get("tech_score", "")
        fs_status = t.get("filter_status", "")
        ai_sum    = t.get("ai_summary", "")
        lines.append(
            f"{pnl_e} <b>{esc(t['ticker'])}</b> {t['direction']}  "
            f"{reason}  <b>{pnl:+.2f}%</b>  "
            f"<i>{t.get('closed_at', '')[:16].replace('T', ' ')}</i>"
        )
        if ts_score:
            lines.append(f"   ТА: {ts_score}/100  ФС: {esc(fs_status)}")
        if ai_sum:
            lines.append(f"   🤖 {esc(ai_sum[:60])}")
        lines.append("")
    if total > 20:
        lines.append(f"<i>... и ещё {total - 20} сделок. Используй /stats для полной статистики.</i>")

    await update.message.reply_text("\n".join(lines), parse_mode="HTML")

@admin_only
async def cmd_settings(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Показывает текущие настройки бота с кнопками для изменения каждой."""
    settings = get_bot_settings()
    lines = ["🔧 <b>Настройки бота</b>", "<i>Пороги, влияющие на сигналы</i>", ""]
    kb = []
    for key, value in settings.items():
        label = BOT_SETTINGS_LABELS.get(key, key)
        default = BOT_SETTINGS_DEFAULTS.get(key)
        changed_mark = " ✏️" if value != default else ""
        lines.append(f"• {label}: <b>{value}</b>{changed_mark}")
        kb.append([InlineKeyboardButton(f"✏️ {label}", callback_data=f"setcfg_{key}")])
    kb.append([InlineKeyboardButton("↩️ Сбросить всё к дефолтам", callback_data="setcfg_reset")])
    lines.append("\n<i>✏️ - значение изменено от дефолта</i>")
    await update.message.reply_text(
        "\n".join(lines), parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb)
    )

async def cmd_why(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """
    /why TICKER - показывает Decision Log последнего сигнала по бумаге:
    какой гейт что решил и почему. Именно то самое "почему я открыл эту
    сделку", структурированно, а не как текст в саммари.
    """
    if not context.args:
        await update.message.reply_text("Использование: /why TICKER\nНапример: /why SBER")
        return
    ticker = normalize_ticker(context.args[0])
    saved = _load_last_decision(ticker)
    if not saved:
        await update.message.reply_text(
            f"Пока нет сохранённого решения по {esc(ticker)} - сначала должен пройти хотя бы один анализ (скан или /analyze)."
        )
        return

    name = MOEX_STOCKS.get(ticker, ("", ticker, ""))[1]
    lines = [f"🔍 <b>Почему {esc(ticker)} ({esc(name)}) получил такой статус</b>",
             f"<i>{esc(saved.get('ts', ''))}</i>", ""]
    for gate in saved.get("decision_log", []):
        icon = {"PASS": "✅", "CONFIRMED": "✅", "WEAK": "🟡",
                "BLOCK": "🚫", "BLOCKED": "🚫", "WARN": "⚠️",
                "NEWS_ONLY": "📢", "NO_SIGNAL": "⚪", "PENDING": "⏳"}.get(gate.get("result", ""), "⚪")
        lines.append(f"{icon} <b>{esc(gate.get('gate', ''))}</b>: {esc(str(gate.get('result', '')))}")
        if gate.get("detail"):
            lines.append(f"   <i>{esc(str(gate['detail']))}</i>")
    lines.append("")
    lines.append(f"<b>Итоговый статус:</b> {esc(saved.get('filter_status', ''))}")
    await update.message.reply_text("\n".join(lines), parse_mode="HTML")

async def cmd_outcome_stats(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Статистика по исходам ВСЕХ сигналов (не только взятых в реальную сделку)."""
    entries = _lrange_log(RK_OUTCOME_STATS, 500)
    if not entries:
        await update.message.reply_text(
            "📭 Пока нет разрешённых исходов сигналов.\n"
            "Проверка идёт автоматически каждые 5 минут после появления сигнала."
        )
        return

    total = len(entries)
    tp_hits  = [e for e in entries if "tp" in e.get("outcome", "")]
    sl_hits  = [e for e in entries if e.get("outcome") == "sl_hit"]
    expired  = [e for e in entries if e.get("outcome") == "expired_no_move"]

    win_rate = len(tp_hits) / total * 100 if total else 0
    avg_pnl  = sum(e.get("pnl_pct", 0) for e in entries) / total if total else 0

    lines = [
        f"📊 <b>Статистика по ВСЕМ сигналам</b> ({total} шт.)",
        f"<i>Включает сигналы которые не были взяты в реальную сделку</i>",
        "",
        f"🎯 Достигли TP: {len(tp_hits)} ({len(tp_hits)/total*100:.0f}%)",
        f"🛑 Выбили SL: {len(sl_hits)} ({len(sl_hits)/total*100:.0f}%)",
        f"⏱ Протухли без движения: {len(expired)} ({len(expired)/total*100:.0f}%)",
        "",
        f"Средний P&L по всем сигналам: <b>{avg_pnl:+.2f}%</b>",
        f"<i>после издержек (~{2 * float(get_bot_settings().get('autotrade_fee_pct', 0.05)) + 0.06:.2f}% за круг): {avg_pnl - (2 * float(get_bot_settings().get('autotrade_fee_pct', 0.05)) + 0.06):+.2f}%</i>",
        "",
    ]

    by_status: dict[str, list] = {}
    for e in entries:
        by_status.setdefault(e.get("filter_status", "?"), []).append(e)

    lines.append("📋 <b>По статусу фильтра:</b>")
    for status, items in sorted(by_status.items(), key=lambda x: -len(x[1])):
        s_tp = len([i for i in items if "tp" in i.get("outcome", "")])
        s_avg = sum(i.get("pnl_pct", 0) for i in items) / len(items)
        lines.append(f"  {status}: {len(items)} сигн., винрейт {s_tp/len(items)*100:.0f}%, avg {s_avg:+.2f}%")

    # 🟢 Разбивка по AI confidence - отвечает на вопрос "уверенность ИИ
    # реально предсказывает исход, или это просто число для галочки".
    entries_with_conf = [e for e in entries if e.get("ai_confidence")]
    if entries_with_conf:
        buckets = {"70-79%": [], "80-89%": [], "90-100%": []}
        for e in entries_with_conf:
            c = e.get("ai_confidence", 0)
            if c >= 90:
                buckets["90-100%"].append(e)
            elif c >= 80:
                buckets["80-89%"].append(e)
            elif c >= 70:
                buckets["70-79%"].append(e)
        lines.append("")
        lines.append("🤖 <b>По уверенности AI</b> (ниже 70% вес и так зануляется):")
        for label, items in buckets.items():
            if not items:
                continue
            b_tp = len([i for i in items if "tp" in i.get("outcome", "")])
            b_avg = sum(i.get("pnl_pct", 0) for i in items) / len(items)
            lines.append(f"  {label}: {len(items)} сигн., винрейт {b_tp/len(items)*100:.0f}%, avg {b_avg:+.2f}%")

    # 🟢 Сравнение движков v1 (боевые гейты) vs v2 (SHADOW, экспериментальные
    # баллы) - именно то, ради чего v2 вообще ведётся: не гадать, какая
    # система лучше, а увидеть на реальных цифрах через недели/месяцы.
    by_engine: dict[str, list] = {}
    for e in entries:
        by_engine.setdefault(e.get("engine", "v1"), []).append(e)
    if "v2" in by_engine:
        lines.append("")
        lines.append("⚔️ <b>v1 (боевой) vs v2 (SHADOW):</b>")
        for eng in ("v1", "v2"):
            items = by_engine.get(eng, [])
            if not items:
                continue
            e_tp = len([i for i in items if "tp" in i.get("outcome", "")])
            e_avg = sum(i.get("pnl_pct", 0) for i in items) / len(items)
            label = "v1 боевой" if eng == "v1" else "v2 shadow"
            lines.append(f"  {label}: {len(items)} сигн., винрейт {e_tp/len(items)*100:.0f}%, avg {e_avg:+.2f}%")

    has_mfe_mae = any("mfe_pct" in e for e in entries)
    if has_mfe_mae:
        avg_mfe = sum(e.get("mfe_pct", 0) for e in entries) / total
        avg_mae = sum(e.get("mae_pct", 0) for e in entries) / total

        lines.append("")
        lines.append("📈 <b>MFE/MAE (макс. движение по пути):</b>")
        lines.append(f"  Средний MFE (лучшая точка): <b>{avg_mfe:+.2f}%</b>")
        lines.append(f"  Средний MAE (худшая точка): <b>{avg_mae:+.2f}%</b>")

        losers = [e for e in entries if e.get("outcome") == "sl_hit"]
        if losers:
            avg_mfe_losers = sum(e.get("mfe_pct", 0) for e in losers) / len(losers)
            if avg_mfe_losers > 0.3:
                lines.append(
                    f"  ⚠️ На сделках с SL цена в среднем заходила в плюс "
                    f"на {avg_mfe_losers:+.2f}% перед разворотом - "
                    f"возможно стоит фиксировать частичную прибыль раньше."
                )

        winners = [e for e in entries if "tp" in e.get("outcome", "")]
        if winners:
            avg_mae_winners = sum(e.get("mae_pct", 0) for e in winners) / len(winners)
            if avg_mae_winners < -0.5:
                lines.append(
                    f"  ℹ️ На прибыльных сделках цена в среднем уходила в минус "
                    f"на {avg_mae_winners:.2f}% перед разворотом к TP - "
                    f"текущий SL даёт этому пространство."
                )

    await update.message.reply_text("\n".join(lines), parse_mode="HTML")

async def cmd_sectors(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Показывает все активные секторальные геополитические/событийные модификаторы."""
    modifiers = _load_sector_modifiers()
    if not modifiers:
        await update.message.reply_text(
            "🌍 <b>Секторальные модификаторы</b>\n\n"
            "Сейчас нет активных геополитических/событийных факторов "
            "по секторам. Технические сигналы не корректируются.",
            parse_mode="HTML"
        )
        return

    lines = ["🌍 <b>Активные секторальные модификаторы</b>", ""]
    now = time.time()
    for sector, mod in sorted(modifiers.items(), key=lambda x: -x[1]["strength"]):
        direction_e  = "📈" if mod["direction"] == "bullish" else "📉" if mod["direction"] == "bearish" else "➖"
        direction_ru = "бычий" if mod["direction"] == "bullish" else "медвежий" if mod["direction"] == "bearish" else "нейтральный"
        days_left = round((mod["expires_at"] - now) / 86400, 1)
        lines.append(
            f"{direction_e} <b>{esc(sector)}</b> - {direction_ru} "
            f"(сила {mod['strength']}/10, ещё ~{days_left} дн.)"
        )
        lines.append(f"   {esc(mod['reason'])}")
        lines.append("")

    lines.append("<i>Сигналы против этих факторов автоматически понижаются "
                "до WEAK с предупреждением в тексте анализа.</i>")

    await update.message.reply_text("\n".join(lines), parse_mode="HTML")

async def cmd_stats(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Статистика по закрытым сделкам - винрейт, средний P&L, лучший/худший тикер."""
    trades = load_trades()
    closed = [v for v in trades.values() if v.get("status") == "closed"]

    if not closed:
        await update.message.reply_text("📭 Закрытых сделок пока нет.")
        return

    period_days = None
    if context.args:
        arg = context.args[0].lower().replace("d", "").replace("д", "")
        if arg.isdigit():
            period_days = int(arg)

    if period_days:
        cutoff = datetime.now(timezone.utc) - timedelta(days=period_days)
        closed = [t for t in closed
                  if t.get("closed_at") and datetime.fromisoformat(t["closed_at"]).replace(tzinfo=timezone.utc) >= cutoff]
        if not closed:
            await update.message.reply_text(f"📭 Нет закрытых сделок за последние {period_days} дн.")
            return

    total      = len(closed)
    wins       = [t for t in closed if trade_pnl(t) > 0]
    losses     = [t for t in closed if trade_pnl(t) <= 0]
    win_rate   = len(wins) / total * 100 if total else 0
    avg_pnl    = sum(trade_pnl(t) for t in closed) / total if total else 0
    avg_win    = sum(trade_pnl(t) for t in wins) / len(wins) if wins else 0
    avg_loss   = sum(trade_pnl(t) for t in losses) / len(losses) if losses else 0
    total_pnl  = sum(trade_pnl(t) for t in closed)

    by_ticker: dict[str, list] = {}
    for t in closed:
        by_ticker.setdefault(t["ticker"], []).append(trade_pnl(t))
    ticker_avg = {tk: sum(v)/len(v) for tk, v in by_ticker.items()}
    best_ticker  = max(ticker_avg.items(), key=lambda x: x[1]) if ticker_avg else None
    worst_ticker = min(ticker_avg.items(), key=lambda x: x[1]) if ticker_avg else None

    by_reason: dict[str, int] = {}
    for t in closed:
        reason = close_reason_label(trade_close_reason(t))
        by_reason[reason] = by_reason.get(reason, 0) + 1

    longs  = [t for t in closed if t.get("direction") == "LONG"]
    shorts = [t for t in closed if t.get("direction") == "SHORT"]
    long_wr  = (sum(1 for t in longs  if trade_pnl(t) > 0) / len(longs)  * 100) if longs  else 0
    short_wr = (sum(1 for t in shorts if trade_pnl(t) > 0) / len(shorts) * 100) if shorts else 0

    period_label = f"за {period_days} дн." if period_days else "за всё время"
    _tp1_n = sum(1 for t in closed if trade_reached_tp(t)[0])
    _f1, _f2 = _scale_out_fractions()

    # ИСПРАВЛЕНИЕ: Заменены невалидные теги <span> на <b>!
    lines = [
        f"📊 <b>СТАТИСТИКА СДЕЛОК</b> ({period_label})",
        "",
        f"Всего закрыто: <b>{total}</b>",
        f"Винрейт: <b>{win_rate:.1f}%</b> ({len(wins)}/{total})",
        f"TP1 достигнут: <b>{_tp1_n}</b> из {total} ({_tp1_n / total * 100:.0f}%)",
        f"Средний P&L: <b>{avg_pnl:+.2f}%</b>",
        f"Суммарный P&L: <b>{total_pnl:+.2f}%</b>",
        "",
        f"Средний выигрыш: <b>{avg_win:+.2f}%</b>",
        f"Средний убыток: <b>{avg_loss:+.2f}%</b>",
    ]

    lines += ["", f"<i>Модель выхода: {_f1 * 100:.0f}% позиции на TP1, {_f2 * 100:.0f}% на TP2, остаток - по цене выхода "
                  f"(меняется в /settings; 0 и 0 = старый учёт «вся позиция до выхода»)</i>"]

    if longs or shorts:
        lines += ["", "<b>По направлению:</b>"]
        if longs:
            lines.append(f" LONG: {len(longs)} сделок, винрейт {long_wr:.0f}%")
        if shorts:
            lines.append(f" SHORT: {len(shorts)} сделок, винрейт {short_wr:.0f}%")

    if best_ticker and worst_ticker and len(by_ticker) > 1:
        lines += ["", "<b>По тикерам:</b>"]
        lines.append(f" Лучший: {esc(best_ticker[0])} ({best_ticker[1]:+.2f}% сред.)")
        lines.append(f" Худший: {esc(worst_ticker[0])} ({worst_ticker[1]:+.2f}% сред.)")

    if by_reason:
        lines += ["", "<b>Причины закрытия:</b>"]
        for reason, cnt in sorted(by_reason.items(), key=lambda x: -x[1]):
            lines.append(f" {esc(reason)}: {cnt}")

    lines += ["", "<i>/stats 7d - за неделю, /stats 30d - за месяц</i>"]

    await update.message.reply_text("\n".join(lines), parse_mode="HTML")

async def cmd_trades(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Подробный журнал сделок с разбором по каждой позиции."""
    trades = load_trades()
    args = context.args

    if args and args[0].lower() == "history":
        await _show_trades_history(update, trades)
        return

    open_t = {k: v for k, v in trades.items() if v["status"] in ("open", "tp1_hit", "tp2_hit")}
    closed_t = sorted(
        [v for v in trades.values() if v["status"] == "closed"],
        key=lambda x: x.get("closed_at", ""), reverse=True
    )[:5]

    if not open_t and not closed_t:
        await update.message.reply_text(
            "📭 Нет сделок.\n\nОткрыть: /open_trade TICKER LONG/SHORT ENTRY SL TP1 TP2 TP3")
        return

    msg = await update.message.reply_text(
        "⏳ Загружаю текущие цены...", parse_mode="HTML")

    lines = []
    total_pnl = 0.0

    if open_t:
        lines.append(f"📂 <b>Открытые позиции ({len(open_t)}):</b>")
        for k, t in open_t.items():
            ticker    = t["ticker"]
            entry     = t["entry"]
            direction = t["direction"]
            sl  = t.get("sl",  0)
            tp1 = t.get("tp1", 0)
            tp2 = t.get("tp2", 0)
            tp3 = t.get("tp3", 0)

            cur_price = None
            src = MOEX_STOCKS.get(ticker) or FUTURES.get(ticker)
            if src:
                figi = src[0]
                cur_price = await fetch_last_price_tinkoff(figi)
            if cur_price and entry:
                if direction == "LONG":
                    upnl_pct = (cur_price - entry) / entry * 100
                else:
                    upnl_pct = (entry - cur_price) / entry * 100
                total_pnl += upnl_pct
                pnl_e = "📈" if upnl_pct >= 0 else "📉"

                dist_to_tp1 = abs(cur_price - tp1) / abs(entry - tp1) * 100 if tp1 and entry != tp1 else 0
                progress = f" → TP1 {100-dist_to_tp1:.0f}%" if dist_to_tp1 < 100 else " ✅TP1"

                status_e = {"open": "🔵", "tp1_hit": "🟡", "tp2_hit": "🟠"}.get(t["status"], "⚪")
                sl_note  = " (б/у)" if t.get("sl_moved_to_be") else (" (на TP1)" if t.get("sl_moved_to_tp1") else "")

                fl_tp1 = "✅" if t["status"] in ("tp1_hit", "tp2_hit") else ("🎯" if tp1 else "")
                fl_tp2 = "✅" if t["status"] == "tp2_hit" else ("🎯" if tp2 else "")
                fl_tp3 = "🎯" if tp3 else ""

                ts_score = t.get("tech_score", "")
                fs_status = t.get("filter_status", "CONFIRMED")
                ai_sum   = t.get("ai_summary", "")

                lines += [
                    f"{status_e} <b>{esc(ticker)}</b> {'🟩 LONG' if direction == 'LONG' else '🟥 SHORT'}",
                    f"  Вход: {fmt_price(entry)} → Сейчас: <b>{fmt_price(cur_price)}</b>  {pnl_e} <b>{upnl_pct:+.2f}%</b>{progress}",
                    f"  SL: {fmt_price(sl)}{sl_note}",
                    f"  {fl_tp1} TP1: {fmt_price(tp1)}  {fl_tp2} TP2: {fmt_price(tp2)}  {fl_tp3} TP3: {fmt_price(tp3)}",
                ]
                if ts_score:
                    lines.append(f"  📊 ТА: {ts_score}/100  ФС: {esc(fs_status)}")
                if ai_sum:
                    lines.append(f"  🤖 {esc(ai_sum[:80])}")
                lines.append(f"  <code>/close_trade {ticker}</code>")
                lines.append("")

            else:
                lines += [
                    format_trade_status(t),
                    f"  <code>/close_trade {ticker}</code>",
                    "",
                ]

        if len(open_t) > 1:
            total_e = "📈" if total_pnl >= 0 else "📉"
            lines.append(f"<b>Итого нереализованный PnL: {total_e} {total_pnl:+.2f}%</b>")
            lines.append("")

    if closed_t:
        lines.append("📋 <b>Последние закрытые:</b>")
        for t in closed_t:
            pnl   = trade_pnl(t)
            pnl_e = "📈" if pnl >= 0 else "📉"
            reason = close_reason_label(trade_close_reason(t))
            lines.append(
                f"{pnl_e} <b>{esc(t['ticker'])}</b> {t['direction']}  "
                f"{reason}  {pnl:+.2f}%  "
                f"<i>{t.get('closed_at', '')[:16].replace('T', ' ')}</i>"
            )

    if closed_t:
        lines.append("")
        lines.append("📊 <i>Полный архив: /trades history</i>")

    await msg.edit_text("\n".join(lines), parse_mode="HTML")

@admin_only
async def cmd_export_log(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Выгружает лог сигналов в CSV для анализа эффективности AI/скоринга."""
    args  = context.args
    limit = 1000
    if args and args[0].isdigit():
        limit = min(5000, int(args[0]))

    entries = _lrange_log(RK_SIGNAL_LOG, limit)
    if not entries:
        await update.message.reply_text(
            "📭 Лог сигналов пуст.\n\n"
            "Записи появляются автоматически при каждом /analyze и при работе сканера. "
            "Подожди немного и попробуй снова."
        )
        return

    msg = await update.message.reply_text(
        f"⏳ Выгружаю {len(entries)} записей в CSV...")

    entries = list(reversed(entries))

    fieldnames = [
        "ts", "ticker", "tf", "price", "tech_signal", "tech_score",
        "final_signal", "filter_status", "event_type", "event_weight",
        "ai_summary", "ai_skip_reason", "macd_div", "htf_trend", "imoex_regime",
        "candle_progress_pct", "daily_atr_progress_pct",
    ]

    output = io.StringIO()
    writer = csv.DictWriter(output, fieldnames=fieldnames, extrasaction="ignore")
    writer.writeheader()
    for e in entries:
        writer.writerow(e)

    csv_bytes = output.getvalue().encode("utf-8-sig")  
    csv_file  = io.BytesIO(csv_bytes)
    ts_str    = datetime.now(timezone.utc).strftime("%Y%m%d_%H%M")
    csv_file.name = f"signal_log_{ts_str}.csv"

    await msg.delete()
    await update.message.reply_document(
        document=csv_file,
        filename=csv_file.name,
        caption=(
            f"📊 <b>Лог сигналов</b> - {len(entries)} записей\n\n"
            f"Колонки: тикер, скор, итоговый сигнал, статус AI-фильтра "
            f"(CONFIRMED/WEAK/BLOCKED), событие и вес от AI, цена на момент сигнала.\n\n"
            f"Можно открыть в Google Sheets для анализа: считай средний "
            f"исход по группам filter_status или event_weight."
        ),
        parse_mode="HTML",
    )

def _format_scan_row(s: dict) -> str:
    ticker = s["ticker"]
    name   = s["name"]
    price  = s["price"]
    score  = s["tech_score"]
    sector = s["sector"]
    regime = s["regime"]["label"]
    reason = s["tech_reasons"][0] if s["tech_reasons"] else "-"
    sig    = s["tech_signal"]
    na     = s["news_ai"]
    fs     = na.get("filter_status", "NO_SIGNAL")
    ew     = na.get("event_weight", 0)
    fs_e   = {"CONFIRMED": "✅", "WEAK": "🟡", "WATCH": "👀",
              "BLOCKED": "🚫", "NEWS_ONLY": "📢"}.get(fs, "⚪")
    ew_s   = f"+{ew}" if ew > 0 else str(ew)

    sl_tp  = s.get("sl_tp", {})
    sl     = sl_tp.get("sl", 0)
    tp1    = sl_tp.get("tp1", 0)
    tp2    = sl_tp.get("tp2", 0)
    tp3    = sl_tp.get("tp3", 0)
    rr     = sl_tp.get("rr_ratio", 0)
    risk   = sl_tp.get("risk_pct", 0)

    lines = [
        f"<b>{esc(ticker)}</b> - {esc(name)} <i>({esc(sector)})</i>",
        f" 💰 {fmt_price(price)} ₽ | Скор: {score}/100 | {esc(regime)}",
        f" ⚙️ {esc(reason)}",
        f" {fs_e} Новость: {fs} [{ew_s}]",
    ]

    if sl_tp and sl and tp1:
        dir_e = "🟩" if "LONG" in sig else "🟥"
        lines.append(
            f" {dir_e} SL: {fmt_price(sl)} ({risk:.1f}%) | "
            f"TP1: {fmt_price(tp1)} | TP2: {fmt_price(tp2)} | TP3: {fmt_price(tp3)} | R/R {rr:.1f}"
        )
    else:
        lines.append(" ⚠️ Уровни недоступны")

    daily_atr_note = s.get("daily_atr_progress_note", "")
    if daily_atr_note:
        lines.append(f" {daily_atr_note}")

    return "\n".join(lines)

_API_SEMAPHORE: asyncio.Semaphore | None = None

def _get_semaphore() -> asyncio.Semaphore:
    global _API_SEMAPHORE
    if _API_SEMAPHORE is None:
        _API_SEMAPHORE = asyncio.Semaphore(3)
    return _API_SEMAPHORE

async def _analyze_with_semaphore(ticker: str, tf: str, mode_cfg: dict) -> dict | None:
    async with _get_semaphore():
        for attempt in range(3):
            try:
                # ИСПРАВЛЕНИЕ: run_ai=False делает скан супер-быстрым чисто по технике
                result = await analyze_stock(ticker, tf, mode_cfg, run_ai=False)
                return result
            except Exception as e:
                err_str = str(e)
                if "429" in err_str or "Too Many Requests" in err_str:
                    await asyncio.sleep(2 ** attempt)
                else:
                    return None
        return None
TRIGGER_LOOKBACK_5M = 8

async def check_5m_trigger(ticker: str, direction: str) -> dict:
    """
    15m = SETUP (есть ли вообще подходящая ситуация - тренд/объём/качество
    входа, это уже считает compute_tech_score). 5m = TRIGGER (есть ли ТОЧКА
    входа прямо сейчас, а не "сетап был 8 минут назад, часть движения уже
    прошла"). Раньше сигнал уходил в эфир сразу по закрытию 15m свечи -
    вплоть до 15 минут между реальным моментом входа и отправкой сигнала.

    Триггер срабатывает при любом из:
    - пробой локального экстремума последних свечей в сторону сигнала
    - всплеск объёма (>=1.3x среднего) со свечой, закрывшейся в сторону сигнала
    """
    try:
        figi = MOEX_STOCKS.get(ticker, FUTURES.get(ticker, ("",)))[0]
        if not figi:
            return {"triggered": True, "reason": "нет FIGI - пропускаем проверку триггера"}

        df = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_5_MIN", TRIGGER_LOOKBACK_5M)
        if df is None or len(df) < 4:
            return {"triggered": True, "reason": "мало данных 5m - пропускаем проверку триггера"}

        last = df.iloc[-1]
        prior = df.iloc[:-1]
        last_close, last_open, last_vol = float(last["close"]), float(last["open"]), float(last["volume"])
        avg_vol = float(prior["volume"].mean()) if len(prior) else 0
        vol_spike = avg_vol > 0 and last_vol >= avg_vol * 1.3

        if direction == "long":
            breakout = last_close > float(prior["high"].max())
            momentum_confirm = vol_spike and last_close > last_open
            if breakout:
                return {"triggered": True, "reason": f"пробой локального максимума 5m ({fmt_price(last_close)})"}
            if momentum_confirm:
                return {"triggered": True, "reason": f"объём x{last_vol/avg_vol:.1f} на зелёной свече 5m"}
        else:
            breakdown = last_close < float(prior["low"].min())
            momentum_confirm = vol_spike and last_close < last_open
            if breakdown:
                return {"triggered": True, "reason": f"пробой локального минимума 5m ({fmt_price(last_close)})"}
            if momentum_confirm:
                return {"triggered": True, "reason": f"объём x{last_vol/avg_vol:.1f} на красной свече 5m"}

        return {"triggered": False, "reason": "сетап есть (15m), но точки входа на 5m пока нет"}
    except Exception as e:
        logger.debug(f"check_5m_trigger {ticker}: {e}")
        return {"triggered": True, "reason": f"ошибка проверки триггера ({e}) - пропускаем"}

async def compute_setup_score_v2(ticker: str, tf: str = "15m") -> dict | None:
    """
    SHADOW v2 - альтернативная точечная система скоринга (Trend/Regime/HTF/
    VWAP/Structure/Volume/Volatility = 100 баллов) вместо AND-гейтов
    основного движка (compute_tech_score). Полностью независима: свой расчёт,
    свои пороги, не трогает и не читает состояние боевого движка. Нужна
    только для сравнения через /outcome_stats (поле engine="v2") - реальные
    сделки по ней не открываются, кнопки "войти" нет.
    """
    try:
        figi = MOEX_STOCKS.get(ticker, ("",))[0]
        if not figi:
            return None
        interval, _, limit = TF_MAP.get(tf, TF_MAP["15m"])
        df = await fetch_candles_tinkoff(figi, interval, limit)
        if df is None or len(df) < 30:
            return None
        df = calculate_indicators(df, tf)
        df_closed = _drop_forming_candle(df, 15)
        if len(df_closed) < 25:
            return None

        last = df_closed.iloc[-1]
        price = float(last["close"])
        ema9  = float(last.get("ema9", 0) or 0)
        ema20 = float(last.get("ema20", 0) or 0)
        ema50 = float(last.get("ema50", 0) or 0)
        vwap  = float(last.get("vwap", 0) or price)
        atr   = float(last.get("atr", 0) or 0)

        long_score, short_score = 0.0, 0.0
        df_daily = None
        imoex = {}

        # Trend (20) - выравнивание EMA
        if price > ema9 > ema20 > ema50 > 0:
            long_score += 20
        elif price < ema9 < ema20 < ema50 and ema50 > 0:
            short_score += 20
        elif ema20 > 0 and price > ema20:
            long_score += 10
        elif ema20 > 0 and price < ema20:
            short_score += 10

        # Regime (15) - режим IMOEX
        try:
            imoex = await fetch_imoex_regime()
            if imoex.get("regime") == "bull":
                long_score += 15
            elif imoex.get("regime") == "bear":
                short_score += 15
            else:
                long_score += 5; short_score += 5
        except Exception:
            pass

        # HTF (15) - тренд на старшем ТФ
        try:
            htf = await get_htf_trend(ticker, figi, tf)
            if htf.get("trend") == "bull":
                long_score += 15
            elif htf.get("trend") == "bear":
                short_score += 15
        except Exception:
            pass

        # VWAP (15) - положение цены относительно VWAP
        if vwap > 0:
            vwap_dev = (price - vwap) / vwap * 100
            if vwap_dev > 0.3:
                long_score += 15
            elif vwap_dev < -0.3:
                short_score += 15

        # Structure (15) - расстояние до ближайшего уровня в сторону сигнала
        try:
            supports, resistances = find_support_resistance(df_closed, price, tf)
            if resistances:
                dist_res = (min(resistances) - price) / price * 100
                if dist_res > 0.3:
                    long_score += 15
            if supports:
                dist_sup = (price - max(supports)) / price * 100
                if dist_sup > 0.3:
                    short_score += 15
        except Exception:
            pass

        # Volume (10) - перцентиль объёма, непрерывная шкала
        # 🟢 Раньше был плоский бонус +10 ОБЕИМ сторонам разом при vol_pct>=60 -
        # то есть объём вообще не участвовал в выборе направления, только
        # добавлял одинаковое число туда, где и так уже было больше. Вместе
        # с грубыми целыми ступенями остальных факторов (20/10/0, 15/5/0...)
        # это давало разным акциям одинаковые круглые суммы (70/75/80) просто
        # по комбинаторике - не подделка, но и не то разрешение, которое
        # нужно. Теперь бонус непрерывный (0-10 по перцентилю) и усиливает
        # именно то направление, которое уже лидирует по остальным факторам.
        try:
            df_daily = await fetch_daily_candles(ticker, figi)
            vol_pct = calculate_volume_percentile(df_closed, df_daily)
            vol_bonus = max(0.0, min(10.0, (vol_pct - 40) / 6))
            if long_score >= short_score:
                long_score += vol_bonus
            else:
                short_score += vol_bonus
        except Exception:
            pass

        # Volatility (10) - непрерывная шкала близости к "здоровому" ATR%
        if price > 0 and atr > 0:
            atr_pct = atr / price * 100
            ideal = 1.2  # середина разумного интрадей-диапазона 0.3-3.0%
            vola_bonus = max(0.0, 10.0 - abs(atr_pct - ideal) * 5)
            if long_score >= short_score:
                long_score += vola_bonus
            else:
                short_score += vola_bonus

        direction = "long" if long_score >= short_score else "short"
        score = round(max(long_score, short_score), 1)

        # 🟢 v35: ОБЩИЕ для v1 и v2 фильтры - иначе сравнение движков нечестное (раньше v2 не знал
        # ни про сессию, ни про календарь/дивиденды, ни про ликвидность, ни про «позднюю» цену).
        if score >= SHADOW_V2_SCORE_THRESHOLD:
            if not get_session_phase().get("enter", True):
                return None
            if get_liquidity_tier(ticker, df_closed)[0] == "low":
                return None
            if check_calendar_block(ticker).get("block"):
                return None
            if direction == "long" and check_dividend_cutoff(ticker).get("block"):
                return None
            _sm = int(get_bot_settings().get("shorts_regime_mode", 2) or 0)
            if direction == "short" and _sm > 0:
                _reg = (imoex or {}).get("regime", "neutral")
                if not ((_reg == "bear") if _sm >= 2 else (_reg != "bull")):
                    return None
            _ext, _ = entry_extension_verdict(entry_extension_metrics(df_closed, direction, df_daily), None)
            if _ext:
                return None

        return {"ticker": ticker, "direction": direction, "score": score,
                "price": price, "atr": atr, "figi": figi}
    except Exception as e:
        logger.debug(f"compute_setup_score_v2 {ticker}: {e}")
        return None

SHADOW_V2_SCORE_THRESHOLD = 70
_last_shadow_v2_signals: set = set()

# >>> pullback_shadow (shadow engine pb1) >>>
# Теневой движок отката встроен в этот файл.
def _build_pullback_shadow():
    """
    pullback_shadow.py - ТЕНЕВОЙ движок «продолжение после отката» (engine=pb1).

    Ничего не отправляет, ничего не покупает, боевую логику не читает и не меняет.
    Только пишет в Redis (или в файл, если Redis нет) и считает исходы по свечам.

    ИДЕЯ (правила зафиксированы ДО измерения и в ходе эксперимента не меняются):
      1. Импульсная нога внутри сегодняшней основной сессии: от минимума к максимуму H
         размером >= LEG_MIN_ATR * ATR15.
      2. Откат от H: глубина (макс. отход / нога) в [DEPTH_MIN, DEPTH_MAX], откат идёт
         на объёме не выше, чем объём ноги.
      3. Нога должна быть экономически осмысленной: >= LEG_COST_MULT * издержки круга.
      4. Вход - только по подтверждению на 5m (закрытие выше максимумов 2 предыдущих свечей
         на зелёной свече), вход по ОТКРЫТИЮ СЛЕДУЮЩЕЙ свечи (сигнал известен после закрытия).
      5. Стоп за минимумом отката - буфер SL_BUFFER_ATR*ATR15. Цель - возврат к H.
         Выход по времени: HOLD_MAX_BARS 5m-свечей или DAY_END.
      6. Если внутри окна TRIGGER_TTL_BARS подтверждения нет или глубина отката вышла за DEPTH_MAX -
         сетап снят. Минимум отката обновляется новыми минимумами (стоп - за актуальным минимумом).

    ЛОГИРУЕТСЯ ВСЁ, включая отклонённые: у каждой записи полный вектор признаков и
    набор гейтов (какой сработал/нет). Отклонённые по гейту симулируются так же, как
    принятые, - чтобы увидеть, не режет ли гейт прибыль («что стоит фильтр»).

    Все числа - в PBConfig. cfg_id пишется в каждую запись. НЕ МЕНЯЙТЕ конфиг в ходе
    эксперимента: измените -> новый cfg_id -> начинайте сравнение заново.

    Выход симулируется консервативно: если в одной свече и SL и TP - считается SL;
    гэп через стоп - по открытию свечи; гэп через цель - по цене цели (без бонуса).
    Издержки (комиссия 2 стороны + проскальзывание/спред одной суммой) вычитаются в R.

    Подключение: см. INTEGRATION в конце файла.
    """

    import asyncio
    import hashlib
    import html as _html
    import json
    import logging
    import os
    import time
    from dataclasses import dataclass, field, asdict
    from datetime import datetime, timedelta, timezone
    from typing import Any, Awaitable, Callable, Optional

    import numpy as np
    import pandas as pd

    logger = logging.getLogger("pullback_shadow")

    MSK = timezone(timedelta(hours=3))
    ENGINE = "pb1"
    PREFIX = "moex:pb_shadow"
    IV_5M = "CANDLE_INTERVAL_5_MIN"
    IV_15M = "CANDLE_INTERVAL_15_MIN"


    # ───────────────────────────── конфиг ─────────────────────────────
    @dataclass(frozen=True)
    class PBConfig:
        # окно, когда ищем новые сетапы (минуты от полуночи МСК)
        entry_from_min: int = 10 * 60 + 30
        entry_to_min: int = 16 * 60 + 30
        session_start_min: int = 10 * 60          # начало основной сессии (сброс VWAP)
        day_end_min: int = 18 * 60 + 30           # принудительный выход
        # импульсная нога (15m)
        leg_lookback_bars: int = 16               # 4 часа
        leg_min_atr: float = 2.5
        atr_len: int = 14
        # откат
        min_pb_bars: int = 2
        max_bars_since_high: int = 8
        depth_min: float = 0.30
        depth_max: float = 0.65
        pb_vol_ratio_max: float = 1.0
        # издержки
        fee_pct_side: float = 0.05                # как autotrade_fee_pct в боте
        slip_pct_round: float = 0.06              # как допущение в боте (круг)
        leg_cost_mult: float = 6.0
        # триггер 5m
        trigger_ttl_bars: int = 9                 # 45 минут
        trigger_lookback: int = 2
        # геометрия
        sl_buffer_atr: float = 0.25
        risk_min_cost_mult: float = 3.0
        # Коридор стопа должен быть непустым: risk_min = risk_min_cost_mult*cost (48 bps) <= risk_max_atr*ATR15,
        # т.е. при 2.5 торгуемы бумаги с ATR15 >= ~0.19%. При 1.5 было бы >= 0.32% - большинство ликвидных бумаг
        # не прошли бы по построению (проверено тестом test_corridor_feasible).
        risk_max_atr: float = 2.5
        rr_min: float = 1.5
        hold_max_bars: int = 36                   # 3 часа
        # служебное
        stale_hours: float = 36.0

        def cost_bps(self) -> float:
            return 2.0 * self.fee_pct_side * 100.0 + self.slip_pct_round * 100.0

        def cfg_id(self) -> str:
            raw = json.dumps(asdict(self), sort_keys=True)
            return hashlib.md5(raw.encode()).hexdigest()[:8]


    FetchFn = Callable[..., Awaitable[Optional[pd.DataFrame]]]


    @dataclass
    class Deps:
        """fetch_candles(figi, interval, limit, dt_from=None, dt_to=None) -> DataFrame|None
        (колонки timestamp/open/high/low/close/volume; dt_* - naive UTC)."""
        fetch_candles: FetchFn
        watchlist: Callable[[], list]
        figi_of: Callable[[str], str]
        get_redis: Callable[[], Any] = field(default=lambda: None)
        fee_pct: Optional[Callable[[], float]] = None
        cfg: PBConfig = field(default_factory=PBConfig)
        notify: Optional[Callable[[str], Awaitable[Any]]] = None      # async (html_text) -> None; None = без уведомлений
        name_of: Callable[[str], str] = field(default=lambda t: t)
        on_trigger: Optional[Callable[[dict, dict], Any]] = None     # sync (rec, oc): подтверждение сетапа -> общая статистика
        store_file: str = "pullback_shadow.json"
        max_resolve_tickers: int = 60
        concurrency: int = 6


    # ───────────────────────────── хранилище ─────────────────────────────
    class Store:
        def __init__(self, get_redis: Callable[[], Any], file_path: str):
            self._get_redis = get_redis
            self._file = file_path
            self._setups: dict[str, dict] = {}
            self._funnel: dict[str, dict] = {}
            self._file_loaded = False

        def _r(self):
            try:
                return self._get_redis()
            except Exception:
                return None

        # --- файл (запасной вариант) ---
        def _load_file(self):
            if self._file_loaded:
                return
            self._file_loaded = True
            try:
                if os.path.exists(self._file):
                    with open(self._file, "r", encoding="utf-8") as f:
                        d = json.load(f)
                    self._setups = d.get("setups", {})
                    self._funnel = d.get("funnel", {})
            except Exception as e:
                logger.warning(f"pb store: файл не прочитан: {e}")

        def _save_file(self):
            try:
                tmp = self._file + ".tmp"
                with open(tmp, "w", encoding="utf-8") as f:
                    json.dump({"setups": self._setups, "funnel": self._funnel}, f, ensure_ascii=False)
                os.replace(tmp, self._file)
            except Exception as e:
                logger.warning(f"pb store: файл не записан: {e}")

        # --- API ---
        def all_setups(self) -> dict[str, dict]:
            r = self._r()
            if r:
                try:
                    raw = r.hgetall(f"{PREFIX}:setups")
                    return {k: json.loads(v) for k, v in raw.items()}
                except Exception as e:
                    logger.warning(f"pb store: redis hgetall: {e}")
            self._load_file()
            return dict(self._setups)

        def exists(self, rec_id: str) -> bool:
            r = self._r()
            if r:
                try:
                    return bool(r.hexists(f"{PREFIX}:setups", rec_id))
                except Exception as e:
                    logger.warning(f"pb store: redis hexists: {e}")
            self._load_file()
            return rec_id in self._setups

        def put(self, rec: dict) -> None:
            r = self._r()
            if r:
                try:
                    r.hset(f"{PREFIX}:setups", rec["id"], json.dumps(rec, ensure_ascii=False))
                    return
                except Exception as e:
                    logger.warning(f"pb store: redis hset: {e}")
            self._load_file()
            self._setups[rec["id"]] = rec
            self._save_file()

        def incr_funnel(self, day: str, counts: dict[str, int]) -> None:
            if not counts:
                return
            r = self._r()
            if r:
                try:
                    key = f"{PREFIX}:funnel:{day}"
                    for k, n in counts.items():
                        r.hincrby(key, k, int(n))
                    r.expire(key, 60 * 60 * 24 * 120)
                    return
                except Exception as e:
                    logger.warning(f"pb store: redis hincrby: {e}")
            self._load_file()
            d = self._funnel.setdefault(day, {})
            for k, n in counts.items():
                d[k] = d.get(k, 0) + int(n)
            self._save_file()

        def funnel_days(self, days: int) -> dict[str, dict]:
            out: dict[str, dict] = {}
            today = datetime.now(MSK).date()
            r = self._r()
            for i in range(days):
                day = (today - timedelta(days=i)).isoformat()
                if r:
                    try:
                        h = r.hgetall(f"{PREFIX}:funnel:{day}")
                        if h:
                            out[day] = {k: int(v) for k, v in h.items()}
                        continue
                    except Exception as e:
                        logger.warning(f"pb store: redis funnel: {e}")
                self._load_file()
                if day in self._funnel:
                    out[day] = dict(self._funnel[day])
            return out


    # ───────────────────────────── вспомогательное ─────────────────────────────
    def _prep(df: Optional[pd.DataFrame]) -> Optional[pd.DataFrame]:
        if df is None or len(df) == 0:
            return None
        d = df.copy()
        d["timestamp"] = pd.to_datetime(d["timestamp"], utc=True)
        for c in ("open", "high", "low", "close", "volume"):
            d[c] = pd.to_numeric(d[c], errors="coerce")
        d = d.dropna(subset=["open", "high", "low", "close"]).sort_values("timestamp").reset_index(drop=True)
        d["volume"] = d["volume"].fillna(0.0)
        return d if len(d) else None


    def _closed_only(df: pd.DataFrame, minutes: int, now_utc: datetime) -> pd.DataFrame:
        end = df["timestamp"] + pd.Timedelta(minutes=minutes)
        return df[end <= pd.Timestamp(now_utc)].reset_index(drop=True)


    def _atr(df: pd.DataFrame, n: int) -> pd.Series:
        pc = df["close"].shift(1)
        tr = pd.concat([df["high"] - df["low"], (df["high"] - pc).abs(), (df["low"] - pc).abs()], axis=1).max(axis=1)
        return tr.ewm(alpha=1.0 / n, adjust=False, min_periods=n).mean()


    def _msk_minutes(ts: pd.Series) -> pd.Series:
        t = ts.dt.tz_convert(MSK)
        return t.dt.hour * 60 + t.dt.minute


    def _today_session(df: pd.DataFrame, now_utc: datetime, cfg: PBConfig) -> pd.DataFrame:
        t = df["timestamp"].dt.tz_convert(MSK)
        today = now_utc.astimezone(MSK).date()
        m = (t.dt.date == today) & ((t.dt.hour * 60 + t.dt.minute) >= cfg.session_start_min)
        return df[m].reset_index(drop=True)


    def _to_naive_utc(ts: pd.Timestamp) -> datetime:
        return pd.Timestamp(ts).tz_convert("UTC").to_pydatetime().replace(tzinfo=None)


    def session_vwap_dist_atr(df5_closed: Optional[pd.DataFrame], now_utc: datetime, cfg: PBConfig,
                              s: int, atr: float) -> Optional[float]:
        """Расстояние close от сессионного VWAP (5m, сброс на основную сессию) в ATR, знак - по направлению
        сделки (+ = цена по нашу сторону от VWAP). ТОЛЬКО признак для логов, в решениях не участвует."""
        try:
            if df5_closed is None or len(df5_closed) < 6 or not atr or atr <= 0:
                return None
            d = _today_session(df5_closed, now_utc, cfg)
            if len(d) < 6 or d["volume"].sum() <= 0:
                return None
            tp = (d["high"] + d["low"] + d["close"]) / 3.0
            vwap = float((tp * d["volume"]).sum() / d["volume"].sum())
            return float(s * (d["close"].iloc[-1] - vwap) / atr)
        except Exception:
            return None


    # ───────────────────────────── детектор сетапа ─────────────────────────────
    def detect_setup(df15_closed: pd.DataFrame, now_utc: datetime, cfg: PBConfig, s: int,
                     cost_bps: float) -> tuple[str, Optional[dict]]:
        """Работает в «пространстве лонга»: для шорта цены умножены на -1 (hi=-low, lo=-high, cl=-close).
        Возвращает (стадия, info). Стадии без записи: no_leg / pb_young / pb_stale / shallow.
        Стадия 'structure' - есть запись (принята или отклонена гейтом)."""
        atr_s = _atr(df15_closed, cfg.atr_len)
        atr = float(atr_s.iloc[-1]) if len(atr_s) else float("nan")
        if not np.isfinite(atr) or atr <= 0:
            return "no_leg", None

        day = _today_session(df15_closed, now_utc, cfg)
        w = day.tail(cfg.leg_lookback_bars).reset_index(drop=True)
        if len(w) < 6:
            return "no_leg", None

        if s > 0:
            hi, lo, cl = w["high"].to_numpy(), w["low"].to_numpy(), w["close"].to_numpy()
        else:
            hi, lo, cl = (-w["low"]).to_numpy(), (-w["high"]).to_numpy(), (-w["close"]).to_numpy()
        vol = w["volume"].to_numpy()

        i_h = int(np.argmax(hi))
        H = float(hi[i_h])
        i_l = int(np.argmin(lo[: i_h + 1]))
        L = float(lo[i_l])
        leg = H - L
        if i_l >= i_h or leg < cfg.leg_min_atr * atr:
            return "no_leg", None

        after_n = len(w) - 1 - i_h
        if after_n < cfg.min_pb_bars:
            return "pb_young", None
        if after_n > cfg.max_bars_since_high:
            return "pb_stale", None

        pb_low = float(lo[i_h + 1:].min())
        depth_max_obs = (H - pb_low) / leg
        if depth_max_obs < cfg.depth_min:
            return "shallow", None
        depth_now = (H - float(cl[-1])) / leg

        leg_vol = vol[i_l + 1: i_h + 1] if i_h > i_l else vol[i_l: i_h + 1]
        leg_vol_avg = float(leg_vol.mean()) if len(leg_vol) else 0.0
        pb_vol_avg = float(vol[i_h + 1:].mean())
        vol_ratio = (pb_vol_avg / leg_vol_avg) if leg_vol_avg > 0 else float("nan")

        last_close = abs(float(cl[-1]))
        leg_bps = leg / last_close * 1e4
        gates = {
            "leg_cost": bool(leg_bps >= cfg.leg_cost_mult * cost_bps),
            "depth": bool(depth_max_obs <= cfg.depth_max),
            "pb_volume": bool(np.isfinite(vol_ratio) and vol_ratio <= cfg.pb_vol_ratio_max),
        }
        reject = next((g for g in ("leg_cost", "depth", "pb_volume") if not gates[g]), None)

        last_ts = w["timestamp"].iloc[-1]
        h_ts = w["timestamp"].iloc[i_h]
        arm_ts = last_ts + pd.Timedelta(minutes=15)
        info = {
            "H": s * H, "L": s * L, "pb_low": s * pb_low,        # реальные цены
            "atr15": atr, "arm_ts": arm_ts.isoformat(), "h_ts": h_ts.isoformat(),
            "feat": {
                "leg_atr": round(leg / atr, 3), "leg_bps": round(leg_bps, 1),
                "atr15_pct": round(atr / last_close * 100, 3),
                "depth_max_obs": round(depth_max_obs, 3), "depth_now": round(depth_now, 3),
                "bars_since_high": int(after_n),
                "pb_vol_ratio": None if not np.isfinite(vol_ratio) else round(vol_ratio, 3),
                "leg_bars": int(i_h - i_l),
            },
            "gates": gates, "reject": reject,
        }
        return "structure", info


    # ───────────────────────────── геометрия сделки ─────────────────────────────
    def _geometry(entry: float, pbl: float, H: float, atr: float, cost_bps: float, cfg: PBConfig) -> dict:
        """Все величины - в «пространстве лонга». Возвращает sl/tp/risk/reward и причину отказа (или None)."""
        sl = pbl - cfg.sl_buffer_atr * atr
        tp = H
        risk = entry - sl
        reward = tp - entry
        g: dict[str, Any] = {"sl": sl, "tp": tp, "risk": risk, "reward": reward, "geo_reject": None}
        if risk <= 0 or reward <= 0:
            g["geo_reject"] = "risk_nonpositive" if risk <= 0 else "tp_behind"
            g["invalid"] = True
            return g
        risk_bps = risk / abs(entry) * 1e4
        g["risk_bps"] = round(risk_bps, 1)
        g["rr"] = round(reward / risk, 2)
        if risk_bps < cfg.risk_min_cost_mult * cost_bps:
            g["geo_reject"] = "risk_small"
        elif risk > cfg.risk_max_atr * atr:
            g["geo_reject"] = "risk_big"
        elif reward / risk < cfg.rr_min:
            g["geo_reject"] = "rr_low"
        return g


    # ───────────────────────────── симулятор исхода ─────────────────────────────
    def simulate(rec: dict, df5_closed: pd.DataFrame, cfg: PBConfig) -> dict:
        """Возвращает {'final': bool, ...поля исхода}. Только по ЗАКРЫТЫМ 5m-свечам.
        Пересчитывается с нуля при каждом вызове - без скрытого состояния."""
        s = int(rec["s"])
        ts = df5_closed["timestamp"].reset_index(drop=True)
        if s > 0:
            hi, lo = df5_closed["high"].to_numpy(), df5_closed["low"].to_numpy()
            op, cl = df5_closed["open"].to_numpy(), df5_closed["close"].to_numpy()
        else:
            hi, lo = (-df5_closed["low"]).to_numpy(), (-df5_closed["high"]).to_numpy()
            op, cl = (-df5_closed["open"]).to_numpy(), (-df5_closed["close"]).to_numpy()

        arm = pd.Timestamp(rec["arm_ts"]).tz_convert("UTC").tz_localize(None).to_datetime64()
        ts_np = ts.dt.tz_convert("UTC").dt.tz_localize(None).to_numpy(dtype="datetime64[ns]")
        n = len(df5_closed)
        start = int(np.searchsorted(ts_np, arm, side="left"))
        pb_low = s * float(rec["pb_low"])
        H = s * float(rec["H"])
        atr = float(rec["atr15"])
        cost_bps = float(rec["cost_bps"])

        # Минимум отката ОБНОВЛЯЕТСЯ новыми минимумами (откат часто перехватывает low на тик).
        # Структура считается сломанной, только когда глубина выходит за depth_max - ровно как в гейте глубины.
        # Для записей, уже отклонённых гейтом глубины, отмену не применяем (иначе не измерить цену этого гейта).
        L_t = s * float(rec["L"])
        floor = (H - cfg.depth_max * (H - L_t)) if (rec.get("gates") or {}).get("depth", True) else -np.inf
        pbl = pb_low
        trig = None
        for k in range(start, n):
            if k - start >= cfg.trigger_ttl_bars:
                return {"final": True, "result": "expired_no_trigger"}
            if lo[k] < floor:
                return {"final": True, "result": "invalidated"}
            pbl = min(pbl, float(lo[k]))
            if k >= cfg.trigger_lookback:
                prev_hi = float(hi[k - cfg.trigger_lookback: k].max())
                if cl[k] > prev_hi and cl[k] > op[k]:
                    trig = k
                    break
        if trig is None:
            if n - start >= cfg.trigger_ttl_bars:
                return {"final": True, "result": "expired_no_trigger"}
            return {"final": False}

        e = trig + 1
        if e >= n:
            # свеча входа ещё не закрыта: подтверждение уже есть - даём предварительную геометрию (вход ≈ закрытие триггера)
            ref = float(cl[trig])
            g = _geometry(ref, pbl, H, atr, cost_bps, cfg)
            return {"final": False, "triggered": True, "entry_est": True,
                    "trigger_ts": ts.iloc[trig].isoformat(), "entry": s * ref, "sl": s * g["sl"], "tp": s * g["tp"],
                    "risk_bps": g.get("risk_bps"), "rr": g.get("rr"), "geo_reject": g["geo_reject"]}

        entry = float(op[e])
        g = _geometry(entry, pbl, H, atr, cost_bps, cfg)
        sl, tp, risk = g["sl"], g["tp"], g["risk"]
        out: dict[str, Any] = {
            "entry_ts": ts.iloc[e].isoformat(), "trigger_ts": ts.iloc[trig].isoformat(),
            "entry": s * entry, "sl": s * sl, "tp": s * tp, "geo_reject": g["geo_reject"],
        }
        if g.get("invalid"):
            out.update({"final": True, "result": "geo_invalid"})
            return out
        out["risk_bps"] = g["risk_bps"]
        out["rr"] = g["rr"]

        entry_msk = ts.iloc[e].tz_convert(MSK)
        day_end = entry_msk.normalize() + pd.Timedelta(minutes=cfg.day_end_min)
        mfe = 0.0
        mae = 0.0
        exit_price, result, bars_held = None, None, 0
        for j in range(e, n):
            bars_held = j - e + 1
            mae = max(mae, entry - float(lo[j]))
            if lo[j] <= sl:
                exit_price = min(sl, float(op[j])) if op[j] < sl else sl
                result = "sl"
                break
            mfe = max(mfe, float(hi[j]) - entry)
            if hi[j] >= tp:
                exit_price, result = tp, "tp"
                break
            bar_end = ts.iloc[j].tz_convert(MSK) + pd.Timedelta(minutes=5)
            if bars_held >= cfg.hold_max_bars or bar_end >= day_end:
                exit_price, result = float(cl[j]), "time"
                break
        if result is None:
            return dict(out, final=False, triggered=True, open=True)

        gross_r = (exit_price - entry) / risk
        cost_r = (abs(entry) * cost_bps / 1e4) / risk
        out.update({
            "final": True, "result": result, "bars_held": int(bars_held),
            "gross_R": round(gross_r, 3), "net_R": round(gross_r - cost_r, 3),
            "cost_R": round(cost_r, 3), "mfe_R": round(mfe / risk, 3), "mae_R": round(mae / risk, 3),
        })
        return out


    # ───────────────────────────── сообщения ─────────────────────────────
    _esc = _html.escape
    _FOOT = "<i>Эксперимент (shadow), не рекомендация. Кнопки входа нет.</i>"


    def _p(x: float) -> str:
        x = float(x)
        return f"{x:.{2 if abs(x) >= 100 else (3 if abs(x) >= 10 else 4)}f}"


    def _hm(iso_or_ts) -> str:
        return pd.Timestamp(iso_or_ts).tz_convert(MSK).strftime("%H:%M")


    def _hdr(rec: dict, deps: Deps) -> str:
        icon = "🟩 LONG" if rec["dir"] == "long" else "🟥 SHORT"
        return f"{icon} <b>{_esc(rec['ticker'])}</b> ({_esc(str(deps.name_of(rec['ticker'])))})"


    def msg_arm(rec: dict, deps: Deps, cfg: PBConfig) -> str:
        s = int(rec["s"])
        H_t, L_t = s * float(rec["H"]), s * float(rec["L"])
        floor = s * (H_t - cfg.depth_max * (H_t - L_t))
        f = rec["feat"]
        vr = f.get("pb_vol_ratio")
        until = pd.Timestamp(rec["arm_ts"]) + pd.Timedelta(minutes=5 * cfg.trigger_ttl_bars)
        return (
            "🧪 <b>ОТКАТ · SHADOW · сетап взведён</b>\n"
            f"{_hdr(rec, deps)}\n"
            f"Импульс {'вверх' if s > 0 else 'вниз'} {f['leg_bps'] / 100:.1f}% ({f['leg_atr']:.1f} ATR), "
            f"откат {f['depth_max_obs'] * 100:.0f}% ноги"
            + (f", объём отката {vr:.2f}× от импульса" if vr is not None else "") + "\n"
            f"Экстремум импульса {_p(rec['H'])}, минимум отката {_p(rec['pb_low'])}\n"
            f"⏳ Жду подтверждение на 5m до {_hm(until)} МСК; отмена при уходе за {_p(floor)}\n\n"
            "Вход - только после сообщения «подтверждение».\n" + _FOOT)


    def msg_trigger(rec: dict, oc: dict, deps: Deps, cfg: PBConfig) -> str:
        cost_r = float(rec["cost_bps"]) / float(oc["risk_bps"]) if oc.get("risk_bps") else 0.0
        return (
            "🧪 <b>ОТКАТ · SHADOW · подтверждение</b>\n"
            f"{_hdr(rec, deps)}\n"
            f"Вход {'≈ ' if oc.get('entry_est') else ''}{_p(oc['entry'])} (по рынку после закрытия свечи 5m)\n"
            f"SL {_p(oc['sl'])} · TP {_p(oc['tp'])} (возврат к экстремуму)\n"
            f"Риск {oc['risk_bps'] / 100:.2f}% · R:R 1:{oc['rr']} · издержки ≈ {cost_r:.2f}R\n"
            f"⏱ Тайм-стоп через {cfg.hold_max_bars * 5 // 60} ч или в {cfg.day_end_min // 60}:{cfg.day_end_min % 60:02d} МСК\n\n"
            + _FOOT)


    _RES_ICON = {"tp": "✅ цель достигнута", "sl": "🛑 стоп", "time": "⏱ выход по времени"}


    def msg_result(rec: dict, oc: dict, deps: Deps, late: bool) -> str:
        head = "🧪 <b>ОТКАТ · SHADOW · итог</b>" + (" (постфактум)" if late else "")
        extra = (f"Вход {_p(oc['entry'])} · SL {_p(oc['sl'])} · TP {_p(oc['tp'])}\n" if late else "")
        return (
            f"{head}\n{_hdr(rec, deps)}\n{extra}"
            f"{_RES_ICON.get(oc['result'], oc['result'])}: <b>{oc['net_R']:+.2f}R</b> после издержек "
            f"(gross {oc['gross_R']:+.2f}R)\n"
            f"MFE {oc['mfe_R']:.2f}R / MAE {oc['mae_R']:.2f}R · держали {oc['bars_held'] * 5} мин")


    def _close_reason(oc: dict, cfg: PBConfig) -> str:
        res, geo = oc.get("result"), oc.get("geo_reject")
        if geo == "rr_low":
            return f"после подтверждения мало хода до цели (R:R {oc.get('rr')} < {cfg.rr_min})"
        if geo == "risk_small":
            return "стоп слишком узкий относительно издержек"
        if geo == "risk_big":
            return "стоп слишком широкий"
        if geo in ("risk_nonpositive", "tp_behind") or res == "geo_invalid":
            return "цена уже ушла за цель до входа"
        if res == "expired_no_trigger":
            return f"подтверждения не было за {cfg.trigger_ttl_bars * 5} мин"
        if res == "invalidated":
            return "откат вышел за допустимую глубину"
        return str(res)


    def msg_closed(rec: dict, oc: dict, deps: Deps, cfg: PBConfig) -> str:
        return (f"🧪 ОТКАТ · SHADOW · снято\n{_hdr(rec, deps)}\nНе вошли: {_close_reason(oc, cfg)}")


    async def _say(deps: Deps, text: str) -> bool:
        if deps.notify is None:
            return False
        try:
            await deps.notify(text)
            return True
        except Exception as e:
            logger.warning(f"pb notify: {e}")
            return False


    async def _notify_progress(deps: Deps, cfg: PBConfig, r: dict, oc: dict) -> bool:
        """Шлёт сообщения по ходу сетапа. Только по принятым записям (reject=None). Возвращает: флаги r изменились."""
        if r.get("reject") is not None:
            return False
        changed = False
        res, geo = oc.get("result"), oc.get("geo_reject")
        # общая статистика: подтверждение (живое или постфактум) регистрируется ОДИН раз, независимо от Telegram
        if deps.on_trigger is not None and not r.get("n_hub") and geo is None and (
                oc.get("triggered") or (oc.get("final") and res in _TRADE_RES)):
            try:
                deps.on_trigger(r, oc)
                r["n_hub"] = True
                changed = True
            except Exception as e:
                logger.warning(f"pb on_trigger: {e}")
        if deps.notify is None:
            return changed
        if not oc.get("final"):
            if oc.get("triggered") and geo is None and not r.get("n_trig") and not r.get("n_end"):
                if await _say(deps, msg_trigger(r, oc, deps, cfg)):
                    r["n_trig"] = True
                    changed = True
            return changed
        if res in _TRADE_RES and geo is None:
            if not r.get("n_res"):
                if await _say(deps, msg_result(r, oc, deps, late=not r.get("n_trig"))):
                    r["n_res"] = True
                    changed = True
            return changed
        # сетап закрыт без сделки (или геометрия при входе не прошла): закрываем цепочку уведомлений
        if (r.get("n_arm") or r.get("n_trig")) and not r.get("n_end"):
            if await _say(deps, msg_closed(r, oc, deps, cfg)):
                r["n_end"] = True
                changed = True
        return changed


    # ───────────────────────────── циклы ─────────────────────────────
    def _in_entry_window(now_utc: datetime, cfg: PBConfig) -> bool:
        m = now_utc.astimezone(MSK)
        if m.weekday() >= 5:
            return False
        mm = m.hour * 60 + m.minute
        return cfg.entry_from_min <= mm <= cfg.entry_to_min


    def _effective_cfg(deps: Deps) -> PBConfig:
        cfg = deps.cfg
        if deps.fee_pct is not None:
            try:
                fee = float(deps.fee_pct())
                if fee > 0 and fee != cfg.fee_pct_side:
                    from dataclasses import replace
                    cfg = replace(cfg, fee_pct_side=fee)
            except Exception:
                pass
        return cfg


    async def scan_cycle(deps: Deps, now_utc: Optional[datetime] = None) -> dict:
        """Раз в 15 минут сразу после закрытия 15m-свечи: ищет структуры, пишет записи."""
        now_utc = now_utc or datetime.now(timezone.utc)
        cfg = _effective_cfg(deps)
        if not _in_entry_window(now_utc, cfg):
            return {"skipped": "window"}
        store = Store(deps.get_redis, deps.store_file)
        cost_bps = cfg.cost_bps()
        cfg_id = cfg.cfg_id()
        day = now_utc.astimezone(MSK).date().isoformat()
        sem = asyncio.Semaphore(deps.concurrency)
        counts: dict[str, int] = {}

        def inc(k: str, n: int = 1):
            counts[k] = counts.get(k, 0) + n

        async def one(ticker: str):
            figi = deps.figi_of(ticker)
            if not figi:
                inc("no_figi")
                return
            async with sem:
                try:
                    raw15 = await deps.fetch_candles(figi, IV_15M, 300)
                except Exception as e:
                    logger.debug(f"pb scan {ticker}: {e}")
                    inc("fetch_fail")
                    return
            df15 = _prep(raw15)
            if df15 is None:
                inc("fetch_fail")
                return
            df15 = _closed_only(df15, 15, now_utc)
            if len(df15) < cfg.atr_len + 3:
                inc("few_bars")
                return
            inc("scanned")
            df5c = None
            for s, dname in ((1, "long"), (-1, "short")):
                stage, info = detect_setup(df15, now_utc, cfg, s, cost_bps)
                if stage != "structure":
                    inc(f"{dname}:{stage}")
                    continue
                rec_id = f"{ticker}_{dname}_{pd.Timestamp(info['h_ts']).strftime('%Y%m%dT%H%M')}"
                if store.exists(rec_id):
                    inc(f"{dname}:dup")
                    continue
                if df5c is None:
                    async with sem:
                        try:
                            df5c = _prep(await deps.fetch_candles(figi, IV_5M, 300))
                            if df5c is not None:
                                df5c = _closed_only(df5c, 5, now_utc)
                        except Exception:
                            df5c = None
                info["feat"]["dist_vwap_atr"] = (None if (v := session_vwap_dist_atr(
                    df5c, now_utc, cfg, s, info["atr15"])) is None else round(v, 3))
                rec = {
                    "id": rec_id, "engine": ENGINE, "cfg_id": cfg_id, "ticker": ticker,
                    "dir": dname, "s": s, "day": day,
                    "hour_msk": now_utc.astimezone(MSK).hour,
                    "arm_ts": info["arm_ts"], "h_ts": info["h_ts"],
                    "H": info["H"], "L": info["L"], "pb_low": info["pb_low"],
                    "atr15": info["atr15"], "cost_bps": cost_bps,
                    "feat": info["feat"], "gates": info["gates"], "reject": info["reject"],
                    "status": "armed", "outcome": None,
                    "created_ts": now_utc.isoformat(timespec="seconds"),
                }
                if rec["reject"] is None:
                    rec["n_arm"] = await _say(deps, msg_arm(rec, deps, cfg))
                store.put(rec)
                inc(f"{dname}:armed" if info["reject"] is None else f"{dname}:rej_{info['reject']}")

        tickers = list(deps.watchlist() or [])
        await asyncio.gather(*[one(t) for t in tickers], return_exceptions=True)
        store.incr_funnel(day, counts)
        return {"scanned": counts.get("scanned", 0), "counts": counts}


    async def resolve_cycle(deps: Deps, now_utc: Optional[datetime] = None) -> dict:
        """Считает исходы для записей в статусе armed по закрытым 5m-свечам."""
        now_utc = now_utc or datetime.now(timezone.utc)
        cfg = _effective_cfg(deps)
        store = Store(deps.get_redis, deps.store_file)
        pend = [r for r in store.all_setups().values() if r.get("status") == "armed"]
        if not pend:
            return {"pending": 0, "resolved": 0}

        groups: dict[tuple, list[dict]] = {}
        for r in pend:
            groups.setdefault((r["ticker"], r["day"]), []).append(r)

        sem = asyncio.Semaphore(deps.concurrency)
        stats = {"pending": len(pend), "resolved": 0, "no_data": 0}

        async def one(key: tuple, recs: list[dict]):
            ticker, _day = key
            figi = deps.figi_of(ticker)
            t_min = min(pd.Timestamp(r["arm_ts"]) for r in recs) - pd.Timedelta(minutes=30)
            dt_from = _to_naive_utc(t_min)
            dt_to = min(now_utc.replace(tzinfo=None), dt_from + timedelta(hours=23))
            df5 = None
            if figi:
                async with sem:
                    try:
                        df5 = _prep(await deps.fetch_candles(figi, IV_5M, 600, dt_from=dt_from, dt_to=dt_to))
                    except Exception as e:
                        logger.debug(f"pb resolve {ticker}: {e}")
            if df5 is not None:
                df5 = _closed_only(df5, 5, now_utc)
            for r in recs:
                age_h = (pd.Timestamp(now_utc) - pd.Timestamp(r["arm_ts"])).total_seconds() / 3600.0
                if df5 is None or len(df5) == 0:
                    if age_h > cfg.stale_hours:
                        r["outcome"] = {"result": "stale_no_data", "final": True, "geo_reject": None}
                        r["status"] = "done"
                        store.put(r)
                        stats["no_data"] += 1
                    continue
                try:
                    oc = simulate(r, df5, cfg)
                except Exception as e:
                    logger.warning(f"pb simulate {r['id']}: {e}")
                    continue
                changed = await _notify_progress(deps, cfg, r, oc)
                if oc.get("final"):
                    oc["resolved_ts"] = now_utc.isoformat(timespec="seconds")
                    r["outcome"] = oc
                    r["status"] = "done"
                    store.put(r)
                    stats["resolved"] += 1
                elif changed:
                    store.put(r)
                elif age_h > cfg.stale_hours:
                    r["outcome"] = {"result": "stale_no_data", "final": True, "geo_reject": None}
                    r["status"] = "done"
                    store.put(r)
                    stats["no_data"] += 1

        items = list(groups.items())[: deps.max_resolve_tickers]
        await asyncio.gather(*[one(k, v) for k, v in items], return_exceptions=True)
        return stats


    async def run_cycle(deps: Deps, do_scan: bool = True, now_utc: Optional[datetime] = None) -> dict:
        """Одна точка входа для сканера. Вызывать КАЖДЫЕ 5 минут: исходы и подтверждения проверяются всегда
        (дёшево: 5m грузится только по тикерам с ожидающим сетапом), новые сетапы ищутся при do_scan=True
        (сразу после закрытия 15m-свечи)."""
        out: dict[str, Any] = {}
        try:
            out["resolve"] = await resolve_cycle(deps, now_utc)
        except Exception as e:
            logger.error(f"pb resolve_cycle: {e}", exc_info=True)
        if do_scan:
            try:
                out["scan"] = await scan_cycle(deps, now_utc)
            except Exception as e:
                logger.error(f"pb scan_cycle: {e}", exc_info=True)
        return out


    # ───────────────────────────── отчёт ─────────────────────────────
    _TRADE_RES = ("sl", "tp", "time")


    def _is_trade(r: dict) -> bool:
        oc = r.get("outcome") or {}
        return oc.get("result") in _TRADE_RES and oc.get("net_R") is not None


    def _agg(rs: list[dict]) -> Optional[dict]:
        rs = [r for r in rs if _is_trade(r)]
        if not rs:
            return None
        net = np.array([r["outcome"]["net_R"] for r in rs], dtype=float)
        gross = np.array([r["outcome"]["gross_R"] for r in rs], dtype=float)
        mfe = np.array([r["outcome"]["mfe_R"] for r in rs], dtype=float)
        mae = np.array([r["outcome"]["mae_R"] for r in rs], dtype=float)
        res = [r["outcome"]["result"] for r in rs]
        return {
            "n": len(rs), "win": float((net > 0).mean() * 100), "net": float(net.mean()),
            "gross": float(gross.mean()), "mfe": float(mfe.mean()), "mae": float(mae.mean()),
            "tp": res.count("tp"), "sl": res.count("sl"), "time": res.count("time"),
        }


    def _fmt(a: Optional[dict]) -> str:
        if not a:
            return "нет закрытых сделок"
        return (f"n={a['n']}, винрейт {a['win']:.0f}%, net {a['net']:+.2f}R (gross {a['gross']:+.2f}R), "
                f"MFE {a['mfe']:.2f}R / MAE {a['mae']:.2f}R, TP/SL/время {a['tp']}/{a['sl']}/{a['time']}")


    def report_text(deps: Deps, days: int = 14) -> str:
        store = Store(deps.get_redis, deps.store_file)
        cutoff = (datetime.now(MSK).date() - timedelta(days=days)).isoformat()
        recs = [r for r in store.all_setups().values() if r.get("day", "") >= cutoff and r.get("engine") == ENGINE]
        lines = [f"🧪 Откат (shadow {ENGINE}), {days} дн., конфиг {deps.cfg.cfg_id()}"]
        fun: dict[str, int] = {}
        for d in store.funnel_days(days).values():
            for k, v in d.items():
                fun[k] = fun.get(k, 0) + v
        if fun:
            lines.append(f"Сканов тикеров: {fun.get('scanned', 0)}")
            for dn in ("long", "short"):
                parts = [f"{k.split(':', 1)[1]} {v}" for k, v in sorted(fun.items()) if k.startswith(dn + ":")]
                if parts:
                    lines.append(f"{dn}: " + ", ".join(parts))
        if not recs:
            lines.append("Записей пока нет.")
            return "\n".join(lines)

        armed_rs = [r for r in recs if r.get("reject") is None]
        pend = sum(1 for r in recs if r.get("status") == "armed")
        lines.append(f"Структур: {len(recs)} (принято {len(armed_rs)}, отклонено {len(recs) - len(armed_rs)}), в ожидании {pend}")
        res_cnt: dict[str, int] = {}
        for r in armed_rs:
            k = (r.get("outcome") or {}).get("result")
            if k:
                res_cnt[k] = res_cnt.get(k, 0) + 1
        if res_cnt:
            lines.append("Принятые, исходы: " + ", ".join(f"{k} {v}" for k, v in sorted(res_cnt.items())))

        tradable = [r for r in armed_rs if _is_trade(r) and (r["outcome"].get("geo_reject") is None)]
        a = _agg(tradable)
        lines.append("")
        lines.append("Торгуемые (все гейты пройдены): " + _fmt(a))
        if a and a["n"] < 30:
            lines.append("⚠️ Меньше 30 сделок - вывод делать рано.")
        for dn in ("long", "short"):
            sub = _agg([r for r in tradable if r["dir"] == dn])
            if sub:
                lines.append(f"  {dn}: " + _fmt(sub))

        # что стоят фильтры: отклонённые, симулированные «как будто вошли»
        lines.append("")
        lines.append("Гипотетически (отклонено гейтом, но смоделировано):")
        any_h = False
        for reason in ("leg_cost", "depth", "pb_volume"):
            sub = _agg([r for r in recs if r.get("reject") == reason])
            if sub:
                any_h = True
                lines.append(f"  {reason}: n={sub['n']}, net {sub['net']:+.2f}R, винрейт {sub['win']:.0f}%")
        for reason in ("risk_small", "risk_big", "rr_low"):
            sub = _agg([r for r in armed_rs if _is_trade(r) and (r["outcome"].get("geo_reject") == reason)])
            if sub:
                any_h = True
                lines.append(f"  {reason}: n={sub['n']}, net {sub['net']:+.2f}R, винрейт {sub['win']:.0f}%")
        if not any_h:
            lines.append("  пока нет данных")
        return "\n".join(lines)


    def csv_bytes(deps: Deps) -> bytes:
        """Плоская выгрузка для офлайн-анализа (бакеты по часам, dist_vwap_atr и т.д.)."""
        import csv
        import io
        store = Store(deps.get_redis, deps.store_file)
        rows = []
        for r in store.all_setups().values():
            oc = r.get("outcome") or {}
            row = {k: r.get(k) for k in ("id", "cfg_id", "ticker", "dir", "day", "hour_msk", "arm_ts",
                                          "H", "L", "pb_low", "atr15", "cost_bps", "reject", "status")}
            row.update({f"f_{k}": v for k, v in (r.get("feat") or {}).items()})
            row.update({f"g_{k}": v for k, v in (r.get("gates") or {}).items()})
            row.update({f"o_{k}": v for k, v in oc.items()})
            rows.append(row)
        cols: list[str] = []
        for row in rows:
            for k in row:
                if k not in cols:
                    cols.append(k)
        buf = io.StringIO()
        w = csv.DictWriter(buf, fieldnames=cols)
        w.writeheader()
        w.writerows(rows)
        return buf.getvalue().encode("utf-8-sig")

    import types as _types
    return _types.SimpleNamespace(**{k: v for k, v in locals().items() if not k.startswith('__')})

try:
    _pb = _build_pullback_shadow()
    _PB_DEPS = _pb.Deps(
        fetch_candles=lambda figi, iv, lim, dt_from=None, dt_to=None:
            fetch_candles_tinkoff(figi, iv, lim, dt_from_arg=dt_from, dt_to_arg=dt_to),
        watchlist=load_watchlist,
        figi_of=lambda t: (MOEX_STOCKS.get(t) or ("",))[0],
        name_of=lambda t: (MOEX_STOCKS.get(t) or ("", t))[1],
        on_trigger=lambda rec, oc: _sh_pb_trigger(rec, oc),
        get_redis=_get_redis,
        fee_pct=lambda: float(get_bot_settings().get("autotrade_fee_pct", 0.05) or 0.05),
    )
except Exception as _pb_err:          # нет файла модуля или ошибка импорта - бот работает как раньше
    _pb = None
    _PB_DEPS = None
    logger.warning(f"pullback_shadow не подключён: {_pb_err}")

async def _pb_send(app, text: str) -> None:
    """Сообщение теневого отката во все чаты сканера. Выключатель - настройка pb_notify (1/0)."""
    if not int(get_bot_settings().get("pb_notify", 1) or 0):
        return
    delivered = 0
    for chat_id in SCANNER_CHAT_IDS:
        try:
            await app.bot.send_message(chat_id, text, parse_mode="HTML")
            delivered += 1
        except Exception as e:
            logger.warning(f"pullback_shadow: отправка в {chat_id} не удалась: {e}")
    if SCANNER_CHAT_IDS and not delivered:
        raise RuntimeError("не доставлено ни в один чат")      # модуль не пометит сообщение как отправленное

async def run_pullback_shadow(app, scan: bool = True):
    """Теневой откат: ничего не торгует и кнопок входа не даёт. Вызывается каждые 5 минут (scan=True - сразу
    после закрытия 15m-свечи: ищем новые сетапы; всегда: ловим подтверждения и считаем исходы)."""
    if _pb is None or _PB_DEPS is None:
        return
    _PB_DEPS.notify = lambda text: _pb_send(app, text)
    await _pb.run_cycle(_PB_DEPS, do_scan=scan)

@admin_only
async def cmd_pbstats(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/pbstats [дней] - отчёт теневого движка отката + CSV для офлайн-анализа."""
    if _pb is None or _PB_DEPS is None:
        await update.message.reply_text("pullback_shadow не подключён (нет файла модуля).")
        return
    try:
        days = int(context.args[0]) if context.args else 14
    except Exception:
        days = 14
    await update.message.reply_text(_pb.report_text(_PB_DEPS, days))
    try:
        data = _pb.csv_bytes(_PB_DEPS)
        if len(data) > 100:
            bio = io.BytesIO(data)
            bio.name = "pb_shadow.csv"
            await update.message.reply_document(document=bio, filename="pb_shadow.csv")
    except Exception as _e:
        logger.warning(f"pbstats csv: {_e}")
# <<< pullback_shadow <<<

# >>> stats_hub (единая статистика всех движков) >>>
def _build_stats_hub():
    """
    stats_hub.py - ЕДИНЫЙ сбор статистики всех движков бота (v1, v2, pb1, news, futures).

    Зачем: через 2-3 недели понять, что приносит прибыль, что нет и что ТОРМОЗИТ прибыльное.

    Что собирается:
      1. СИГНАЛЫ (kind="sent") - всё, что реально ушло в чат любым движком, с признаками и уровнями.
      2. КАНДИДАТЫ (kind="cand") - в т.ч. ОТКЛОНЁННЫЕ: кто и на каком гейте отсечён (stage/reason) + признаки.
         Для отклонённых считается то же самое, что для сигналов: «что было бы, если бы вошли».
      3. ПУТЬ ЦЕНЫ: для каждого элемента - 5m-путь (favorable/adverse/close, % от входа, шаг 0.01%) на окно исхода.
         По пути любую политику SL/TP можно пересчитать офлайн (в т.ч. «дошла бы цена до TP2 ПОСЛЕ TP1»).
      4. ВОРОНКА: персистентные счётчики по движку / причине / часу.
      5. ИСТОРИЯ НАСТРОЕК: хэш настроек в каждой записи + снимки - чтобы не путать периоды.

    Единая «линейка» сравнения движков (одинакова для всех, не зависит от геометрии движка):
      YS-A: SL = 1.0 ATR, TP = 1.5 ATR;  YS-B: SL = 1.0 ATR, TP = 2.5 ATR.
      ATR оценивается одинаково для всех: средний диапазон 5m-свечей за 90 минут ДО входа * 1.7.
    Плюс «собственная геометрия» (SL/TP самого движка): TP1-only, TP2-only, лесенка 50% TP1 + 50% TP2.
    Издержки: комиссия 2 стороны + проскальзывание, вычитаются из каждого исхода.

    Конфликты внутри свечи: SL считается первым (консервативно). Окно исхода - как у основного трекера бота.
    """
    import asyncio
    import csv
    import hashlib
    import io
    import json
    import logging
    import math
    import time
    import zipfile
    from dataclasses import dataclass, field
    from datetime import datetime, timedelta, timezone
    from typing import Any, Awaitable, Callable, Optional

    import pandas as pd

    logger = logging.getLogger("stats_hub")

    MSK = timezone(timedelta(hours=3))
    VERSION = "v56"
    P = "moex:sh"
    TTL_DAYS = 60
    IV_5M = "CANDLE_INTERVAL_5_MIN"
    YS_A = (1.0, 1.5)         # (SL, TP) в ATR
    YS_B = (1.0, 2.5)
    MIN_N = 30                # меньше - выводы делать рано


    @dataclass
    class HubDeps:
        get_redis: Callable[[], Any]
        figi_of: Callable[[str], str]
        fetch_candles: Callable[..., Awaitable[Optional[pd.DataFrame]]]   # (figi, interval, limit, dt_from=None, dt_to=None)
        get_settings: Callable[[], dict]
        window_end: Callable[[datetime], datetime]                         # окно исхода (как _outcome_window_end)
        legacy_outcomes: Callable[[], list] = field(default=lambda: [])
        pb_csv: Optional[Callable[[], bytes]] = None
        funnel_names: dict = field(default_factory=dict)
        fee_pct: Any = 0.05                   # за сторону, % (число или функция без аргументов)
        slip_pct_round: float = 0.06          # круг, %
        max_cands_per_day: int = 700
        eval_max_groups: int = 30

        def fee_now(self) -> float:
            try:
                return float(self.fee_pct() if callable(self.fee_pct) else self.fee_pct)
            except Exception:
                return 0.05

        def cost_pct(self) -> float:
            return 2.0 * self.fee_now() + self.slip_pct_round


    # ───────────────────────────── хранилище ─────────────────────────────
    class HStore:
        """Redis (hash на день) + запасной вариант в памяти. Все методы без исключений наружу."""
        _mem: dict = {}

        def __init__(self, get_redis):
            self._g = get_redis

        def _r(self):
            try:
                return self._g()
            except Exception:
                return None

        def _m(self, key: str) -> dict:
            return HStore._mem.setdefault(key, {})

        # --- базовые операции над hash ---
        def hset(self, key: str, field_: str, value: str, ttl: bool = False):
            r = self._r()
            if r:
                try:
                    r.hset(key, field_, value)
                    if ttl:
                        r.expire(key, 86400 * TTL_DAYS)
                    return
                except Exception as e:
                    logger.warning(f"sh hset {key}: {e}")
            self._m(key)[field_] = value

        def hget(self, key: str, field_: str) -> Optional[str]:
            r = self._r()
            if r:
                try:
                    return r.hget(key, field_)
                except Exception as e:
                    logger.warning(f"sh hget {key}: {e}")
            return self._m(key).get(field_)

        def hexists(self, key: str, field_: str) -> bool:
            r = self._r()
            if r:
                try:
                    return bool(r.hexists(key, field_))
                except Exception as e:
                    logger.warning(f"sh hexists {key}: {e}")
            return field_ in self._m(key)

        def hdel(self, key: str, field_: str):
            r = self._r()
            if r:
                try:
                    r.hdel(key, field_)
                    return
                except Exception as e:
                    logger.warning(f"sh hdel {key}: {e}")
            self._m(key).pop(field_, None)

        def hgetall(self, key: str) -> dict:
            r = self._r()
            if r:
                try:
                    return dict(r.hgetall(key) or {})
                except Exception as e:
                    logger.warning(f"sh hgetall {key}: {e}")
            return dict(self._m(key))

        def hlen(self, key: str) -> int:
            r = self._r()
            if r:
                try:
                    return int(r.hlen(key))
                except Exception as e:
                    logger.warning(f"sh hlen {key}: {e}")
            return len(self._m(key))

        def hincr(self, key: str, field_: str, n: int = 1):
            r = self._r()
            if r:
                try:
                    r.hincrby(key, field_, int(n))
                    r.expire(key, 86400 * TTL_DAYS)
                    return
                except Exception as e:
                    logger.warning(f"sh hincr {key}: {e}")
            d = self._m(key)
            d[field_] = int(d.get(field_, 0)) + int(n)

        # --- прикладные ---
        def put_item(self, it: dict):
            self.hset(f"{P}:i:{it['day']}", it["id"], json.dumps(it, ensure_ascii=False), ttl=True)

        def get_item(self, day: str, id_: str) -> Optional[dict]:
            raw = self.hget(f"{P}:i:{day}", id_)
            try:
                return json.loads(raw) if raw else None
            except Exception:
                return None

        def items_day(self, day: str) -> list[dict]:
            out = []
            for v in self.hgetall(f"{P}:i:{day}").values():
                try:
                    out.append(json.loads(v))
                except Exception:
                    continue
            return out

        def paths_day(self, day: str) -> dict:
            return self.hgetall(f"{P}:p:{day}")


    def _days_back(days: int) -> list[str]:
        today = datetime.now(MSK).date()
        return [(today - timedelta(days=i)).isoformat() for i in range(days)]


    # ───────────────────────────── настройки (история) ─────────────────────────────
    _cfg_cache: dict = {"t": 0.0, "h": ""}


    def settings_hash(deps: HubDeps) -> str:
        now = time.time()
        if _cfg_cache["h"] and now - _cfg_cache["t"] < 30:
            return _cfg_cache["h"]
        try:
            st = deps.get_settings() or {}
            raw = json.dumps(st, sort_keys=True, default=str, ensure_ascii=False)
            h = hashlib.md5(raw.encode()).hexdigest()[:8]
            s = HStore(deps.get_redis)
            if not s.hexists(f"{P}:cfg", h):
                s.hset(f"{P}:cfg", h, json.dumps({"first_seen": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                                                  "settings": st}, ensure_ascii=False, default=str))
            _cfg_cache.update(t=now, h=h)
            return h
        except Exception as e:
            logger.debug(f"sh settings_hash: {e}")
            return _cfg_cache.get("h") or "?"


    # ───────────────────────────── регистрация ─────────────────────────────
    _last_tp: dict = {}        # (ticker, dir) -> (day, id, ts): последний tech_pass-кандидат для привязки к отправленному


    def _day_of(ts_utc: datetime) -> str:
        return ts_utc.astimezone(MSK).date().isoformat()


    def _f(x, nd=2):
        try:
            if x is None:
                return None
            v = float(x)
            return None if (math.isnan(v) or math.isinf(v)) else round(v, nd)
        except Exception:
            return None


    def _register(deps: HubDeps, it: dict) -> bool:
        """Кладёт элемент (если id новый) и ставит на оценку исхода. Возвращает True, если создан."""
        s = HStore(deps.get_redis)
        key = f"{P}:i:{it['day']}"
        if s.hexists(key, it["id"]):
            return False
        ts = datetime.fromisoformat(it["ts"])
        if ts.tzinfo is None:
            ts = ts.replace(tzinfo=timezone.utc)
        it["status"] = "open"
        it["cfg"] = settings_hash(deps)
        try:
            end = deps.window_end(ts)
        except Exception:
            end = ts + timedelta(minutes=240)
        it["end"] = end.isoformat(timespec="seconds")
        s.put_item(it)
        s.hset(f"{P}:open", it["id"], json.dumps({"id": it["id"], "day": it["day"], "ticker": it["ticker"],
                                                  "dir": it["dir"], "ts": it["ts"], "end": it["end"],
                                                  "entry": it["entry"], "atr_pct": it.get("atr_pct")}))
        return True


    def funnel_inc(deps: HubDeps, engine: str, key: str, n: int = 1) -> None:
        try:
            now = datetime.now(MSK)
            HStore(deps.get_redis).hincr(f"{P}:f:{now.date().isoformat()}", f"{engine}|{key}|{now.hour:02d}", n)
        except Exception as e:
            logger.debug(f"sh funnel_inc: {e}")


    def v1_stage(r: dict) -> Optional[tuple]:
        """(stage, reason, direction) по результату analyze_stock; None - кандидата нет (нет направления)."""
        gs = r.get("gates_summary") or {}
        if not gs:
            return None
        sig = r.get("tech_signal", "") or ""
        d = gs.get("direction")
        if d not in ("long", "short"):
            d = "long" if "LONG" in sig else ("short" if "SHORT" in sig else None)
        if d is None:
            return None
        if "LONG" in sig or "SHORT" in sig:
            return "tech_pass", "", d
        if r.get("cut_reason"):
            return "cut", str(r["cut_reason"]), d
        for k, name in (("gate_trend", "trend"), ("gate_vol", "volume"), ("gate_exec", "exec"), ("gate_fresh", "fresh")):
            if gs.get(k) is False:
                return "gate", name, d
        return "other", "", d


    def record_v1_candidate(deps: HubDeps, tf: str, r: dict, now: Optional[datetime] = None) -> None:
        try:
            st = v1_stage(r)
            price = _f(r.get("price"), 6)
            if st is None or not price:
                return
            stage, reason, d = st
            now = now or datetime.now(timezone.utc)
            day = _day_of(now)
            m = now.astimezone(MSK)
            direction = "LONG" if d == "long" else "SHORT"
            gs = r.get("gates_summary") or {}
            cat = r.get("catalyst") or {}
            sl_tp = r.get("sl_tp") or {}
            ticker = r["ticker"] if "ticker" in r else r.get("symbol", "?")
            cid = f"v1_c_{ticker}_{direction[0]}_{day}_{m.hour:02d}_{stage}_{reason}"
            s = HStore(deps.get_redis)
            if stage != "tech_pass" and s.hlen(f"{P}:i:{day}") >= deps.max_cands_per_day:
                return
            try:
                thr = float(deps.get_settings().get("min_catalyst_score", 35) or 0)
            except Exception:
                thr = 35.0
            imx = r.get("imoex_regime")
            it = {
                "id": cid, "engine": "v1", "kind": "cand", "ticker": ticker, "dir": direction, "tf": tf,
                "ts": now.isoformat(timespec="seconds"), "day": day, "hour": m.hour,
                "stage": stage, "reason": reason, "entry": price, "atr_pct": _f(r.get("atr_pct")),
                "sl": _f(sl_tp.get("sl"), 6), "tp1": _f(sl_tp.get("tp1"), 6),
                "tp2": _f(sl_tp.get("tp2"), 6), "tp3": _f(sl_tp.get("tp3"), 6),
                "f": {
                    "rvol": gs.get("rvol"), "rvol_min": gs.get("rvol_min"), "trend": gs.get("trend_score"),
                    "min_trend": gs.get("min_trend"), "vol_pct": _f(gs.get("vol_percentile")), "exec": gs.get("exec_score"),
                    "ext_vwap": gs.get("ext_vwap"), "ext_ema20": gs.get("ext_ema20"), "range_atr": gs.get("range_atr"),
                    "daily_prog": gs.get("daily_prog"), "tier": gs.get("tier"), "pullback_mode": gs.get("pullback_mode"),
                    "pullback_cand": bool(gs.get("pullback_candidate")),
                    "tech_score": r.get("tech_score"), "cat_score": _f(cat.get("score")),
                    "has_cat": bool((cat.get("score") or 0) >= thr) if cat else False,
                    "liq": r.get("liquidity_tier"),
                    "imoex": (imx.get("regime") if isinstance(imx, dict) else None),
                },
                "sent_id": None,
            }
            created = _register(deps, it)
            if created and stage == "tech_pass":
                _last_tp[(ticker, direction)] = (day, cid, now.timestamp())
        except Exception as e:
            logger.debug(f"sh record_v1_candidate: {e}")


    def record_v2_scan(deps: HubDeps, results: list, threshold: float, now: Optional[datetime] = None) -> None:
        """Все результаты v2 со score >= threshold-15: выше порога и «чуть ниже» - чтобы видеть, предсказывает ли score что-то."""
        try:
            now = now or datetime.now(timezone.utc)
            day = _day_of(now)
            m = now.astimezone(MSK)
            for res in results:
                if not res or isinstance(res, Exception):
                    continue
                try:
                    score = float(res["score"])
                    if score < threshold - 15:
                        continue
                    d = res["direction"]
                    direction = "LONG" if d == "long" else "SHORT"
                    stage = "above_thr" if score >= threshold else "below_thr"
                    price = _f(res.get("price"), 6)
                    if not price:
                        continue
                    atr = _f(res.get("atr"), 6)
                    it = {
                        "id": f"v2_c_{res['ticker']}_{direction[0]}_{day}_{m.hour:02d}_{stage}",
                        "engine": "v2", "kind": "cand", "ticker": res["ticker"], "dir": direction, "tf": "15m",
                        "ts": now.isoformat(timespec="seconds"), "day": day, "hour": m.hour,
                        "stage": stage, "reason": "", "entry": price,
                        "atr_pct": _f(atr / price * 100) if atr else None,
                        "sl": None, "tp1": None, "tp2": None, "tp3": None,
                        "f": {"score_v2": score}, "sent_id": None,
                    }
                    _register(deps, it)
                except Exception:
                    continue
        except Exception as e:
            logger.debug(f"sh record_v2_scan: {e}")


    def record_signal(deps: HubDeps, signal_id: str, data: dict) -> None:
        """Сигнал, ушедший в чат (v1 / v2) - вызывается из _pending_outcomes_add (идемпотентно)."""
        try:
            engine = data.get("engine", "v1")
            ts = datetime.fromisoformat(data["signal_ts"])
            if ts.tzinfo is None:
                ts = ts.replace(tzinfo=timezone.utc)
            entry = _f(data.get("entry_price"), 6)
            if not entry:
                return
            m = ts.astimezone(MSK)
            f = {k: data.get(k) for k in ("tech_score", "filter_status", "catalyst_score", "has_catalyst", "rvol",
                                          "ext_vwap", "ext_ema20", "range_atr", "event_type", "ai_confidence")
                 if data.get(k) is not None}
            it = {
                "id": f"{engine}_s_{signal_id}", "engine": engine, "kind": "sent", "ticker": data["ticker"],
                "dir": data["direction"], "tf": data.get("tf", "15m"), "ts": ts.isoformat(timespec="seconds"),
                "day": _day_of(ts), "hour": m.hour, "stage": "sent", "reason": data.get("filter_status", ""),
                "entry": entry, "atr_pct": _f(data.get("atr_pct")),
                "sl": _f(data.get("sl"), 6), "tp1": _f(data.get("tp1"), 6), "tp2": _f(data.get("tp2"), 6),
                "tp3": _f(data.get("tp3"), 6), "f": f, "sent_id": None,
            }
            if _register(deps, it):
                funnel_inc(deps, engine, "sent")
                link = _last_tp.get((data["ticker"], data["direction"]))
                if link and link[0] == it["day"] and ts.timestamp() - link[2] < 3600:
                    s = HStore(deps.get_redis)
                    cand = s.get_item(link[0], link[1])
                    if cand:
                        cand["sent_id"] = it["id"]
                        s.put_item(cand)
        except Exception as e:
            logger.debug(f"sh record_signal: {e}")


    def record_offer(deps: HubDeps, engine: str, ticker: str, direction: str, entry: float,
                     sl=None, tp1=None, tp2=None, tp3=None, atr_pct=None, features: Optional[dict] = None,
                     now: Optional[datetime] = None) -> None:
        """Торговое предложение движка без собственного трекера исхода (news / futures / pb1)."""
        try:
            now = now or datetime.now(timezone.utc)
            m = now.astimezone(MSK)
            it = {
                "id": f"{engine}_o_{ticker}_{direction[0]}_{int(now.timestamp())}", "engine": engine, "kind": "sent",
                "ticker": ticker, "dir": direction, "tf": "", "ts": now.isoformat(timespec="seconds"),
                "day": _day_of(now), "hour": m.hour, "stage": "sent", "reason": "",
                "entry": _f(entry, 6), "atr_pct": _f(atr_pct),
                "sl": _f(sl, 6), "tp1": _f(tp1, 6), "tp2": _f(tp2, 6), "tp3": _f(tp3, 6),
                "f": dict(features or {}), "sent_id": None,
            }
            if it["entry"] and _register(deps, it):
                funnel_inc(deps, engine, "sent")
        except Exception as e:
            logger.debug(f"sh record_offer: {e}")


    # ───────────────────────────── путь цены ─────────────────────────────
    def _norm(df: Optional[pd.DataFrame]) -> Optional[pd.DataFrame]:
        if df is None or len(df) == 0:
            return None
        d = df.copy()
        d["timestamp"] = pd.to_datetime(d["timestamp"], utc=True)
        for c in ("open", "high", "low", "close"):
            d[c] = pd.to_numeric(d[c], errors="coerce")
        return d.dropna(subset=["high", "low", "close"]).sort_values("timestamp").reset_index(drop=True)


    def build_path(df5: pd.DataFrame, ts: datetime, end: datetime, entry: float, direction: str) -> tuple:
        """Возвращает (path_str, ys_atr_pct|None). Путь: на каждую 5m-свечу [ts, end): fav, adv, close - % от входа,
        по направлению сделки, целые в сотых долях процента."""
        t0, t1 = pd.Timestamp(ts), pd.Timestamp(end)
        if t0.tzinfo is None:
            t0 = t0.tz_localize("UTC")
        if t1.tzinfo is None:
            t1 = t1.tz_localize("UTC")
        long_ = direction == "LONG"
        seg = df5[(df5["timestamp"] >= t0) & (df5["timestamp"] < t1)]
        parts = []
        for _, b in seg.iterrows():
            hi, lo, cl = float(b["high"]), float(b["low"]), float(b["close"])
            if long_:
                fav, adv, c = (hi - entry) / entry, (entry - lo) / entry, (cl - entry) / entry
            else:
                fav, adv, c = (entry - lo) / entry, (hi - entry) / entry, (entry - cl) / entry
            parts.append(f"{round(fav * 10000)},{round(adv * 10000)},{round(c * 10000)}")
        pre = df5[(df5["timestamp"] >= t0 - pd.Timedelta(minutes=90)) & (df5["timestamp"] < t0)]
        ys = None
        if len(pre) >= 6:
            rng = ((pre["high"] - pre["low"]) / pre["close"] * 100).mean()
            if rng and rng > 0:
                ys = round(float(rng) * 1.7, 3)
        return ";".join(parts), ys


    def parse_path(s: str) -> list:
        out = []
        if not s:
            return out
        for p in s.split(";"):
            try:
                f, a, c = p.split(",")
                out.append((int(f) / 100.0, int(a) / 100.0, int(c) / 100.0))
            except Exception:
                continue
        return out


    def touch_idx(path: list, level_pct: float, kind: str) -> Optional[int]:
        """Индекс первой свечи, где задет уровень: kind='tp' (fav >= level) или 'sl' (adv >= level)."""
        for i, (f, a, _c) in enumerate(path):
            if (kind == "tp" and f >= level_pct) or (kind == "sl" and a >= level_pct):
                return i
        return None


    def run_policy(path: list, sl_pct: float, tp_pct: float) -> Optional[tuple]:
        """(result, pnl_pct, bar). SL раньше TP внутри одной свечи. Нет касаний - выход по закрытию последней свечи."""
        if not path or sl_pct <= 0:
            return None
        for i, (f, a, _c) in enumerate(path):
            if a >= sl_pct:
                return "sl", -sl_pct, i
            if f >= tp_pct:
                return "tp", tp_pct, i
        return "time", path[-1][2], len(path) - 1


    def _own_levels(it: dict) -> Optional[tuple]:
        e = it.get("entry")
        sl, tp1 = it.get("sl"), it.get("tp1")
        if not e or not sl or not tp1:
            return None
        slp = abs(e - sl) / e * 100
        t1 = abs(tp1 - e) / e * 100
        t2 = abs((it.get("tp2") or 0) - e) / e * 100 if it.get("tp2") else None
        t3 = abs((it.get("tp3") or 0) - e) / e * 100 if it.get("tp3") else None
        if slp <= 0 or t1 <= 0:
            return None
        return slp, t1, t2, t3


    def evaluate_item(it: dict, path: list, cost_pct: float) -> dict:
        """Все производные метрики по пути - детерминированно, на лету (в хранилище лежит только путь)."""
        out: dict[str, Any] = {"bars": len(path)}
        if not path:
            return out
        out["mfe_pct"] = round(max(p[0] for p in path), 2)
        out["mae_pct"] = round(max(p[1] for p in path), 2)
        out["close_pct"] = round(path[-1][2], 2)
        ys = it.get("ys_atr_pct")
        if ys and ys > 0:
            for tag, (ksl, ktp) in (("A", YS_A), ("B", YS_B)):
                r = run_policy(path, ys * ksl, ys * ktp)
                if r:
                    res, pnl, bar = r
                    out[f"ys{tag}_res"] = res
                    out[f"ys{tag}_R"] = round((pnl - cost_pct) / (ys * ksl), 3)
                    out[f"ys{tag}_bar"] = bar
        lv = _own_levels(it)
        if lv:
            slp, t1, t2, t3 = lv
            i_sl = touch_idx(path, slp, "sl")
            i1 = touch_idx(path, t1, "tp")
            i2 = touch_idx(path, t2, "tp") if t2 else None
            i3 = touch_idx(path, t3, "tp") if t3 else None
            ok = lambda i: i is not None and (i_sl is None or i < i_sl)       # noqa: E731
            out["own_sl_pct"] = round(slp, 3)
            out["own_first"] = "sl" if (i_sl is not None and (i1 is None or i_sl <= i1)) else ("tp1" if i1 is not None else "none")
            out["own_tp1_before_sl"] = ok(i1)
            out["own_tp2_before_sl"] = ok(i2) if t2 else None
            out["own_tp3_before_sl"] = ok(i3) if t3 else None
            out["own_quick_sl"] = bool(i_sl is not None and i_sl < 6 and (i1 is None or i_sl <= i1))
            r1 = run_policy(path, slp, t1)
            out["own_R_tp1"] = round((r1[1] - cost_pct) / slp, 3) if r1 else None
            if t2:
                r2 = run_policy(path, slp, t2)
                out["own_R_tp2"] = round((r2[1] - cost_pct) / slp, 3) if r2 else None
                if r1 and r2:
                    out["own_R_ladder"] = round(((0.5 * r1[1] + 0.5 * r2[1]) - cost_pct) / slp, 3)
        return out


    # ───────────────────────────── оценка исходов ─────────────────────────────
    async def evaluate_cycle(deps: HubDeps, now: Optional[datetime] = None) -> dict:
        """Раз в 5 минут: для элементов, у которых окно исхода закончилось, тянет 5m-свечи и сохраняет путь."""
        now = now or datetime.now(timezone.utc)
        s = HStore(deps.get_redis)
        raw = s.hgetall(f"{P}:open")
        due: list[dict] = []
        for v in raw.values():
            try:
                m = json.loads(v)
                end = datetime.fromisoformat(m["end"])
                if end.tzinfo is None:
                    end = end.replace(tzinfo=timezone.utc)
                if now >= end + timedelta(minutes=5):
                    m["_end"] = end
                    due.append(m)
            except Exception:
                continue
        if not due:
            return {"open": len(raw), "due": 0, "done": 0}
        groups: dict[tuple, list[dict]] = {}
        for m in sorted(due, key=lambda x: x["ts"]):
            groups.setdefault((m["ticker"], m["day"]), []).append(m)
        done = nodata = 0
        for (ticker, day), ms in list(groups.items())[: deps.eval_max_groups]:
            figi = deps.figi_of(ticker)
            t_from = min(datetime.fromisoformat(x["ts"]) for x in ms)
            if t_from.tzinfo is None:
                t_from = t_from.replace(tzinfo=timezone.utc)
            t_to = min(now, max(x["_end"] for x in ms) + timedelta(minutes=5))
            df = None
            if figi:
                try:
                    df = _norm(await deps.fetch_candles(
                        figi, IV_5M, 600,
                        dt_from=(t_from - timedelta(minutes=95)).astimezone(timezone.utc).replace(tzinfo=None),
                        dt_to=t_to.astimezone(timezone.utc).replace(tzinfo=None)))
                except Exception as e:
                    logger.debug(f"sh eval fetch {ticker}: {e}")
            for m in ms:
                it = s.get_item(m["day"], m["id"])
                if not it:
                    s.hdel(f"{P}:open", m["id"])
                    continue
                ts = datetime.fromisoformat(it["ts"])
                if ts.tzinfo is None:
                    ts = ts.replace(tzinfo=timezone.utc)
                age_h = (now - ts).total_seconds() / 3600
                path_s, ys = "", None
                if df is not None:
                    path_s, ys = build_path(df, ts, m["_end"], float(it["entry"]), it["dir"])
                if path_s:
                    it["ys_atr_pct"] = ys if ys else (_f(it.get("atr_pct")) if it.get("atr_pct") else None)
                    it["status"] = "done"
                    s.hset(f"{P}:p:{it['day']}", it["id"], path_s, ttl=True)
                    s.put_item(it)
                    s.hdel(f"{P}:open", it["id"])
                    done += 1
                elif age_h > 30:
                    it["status"] = "no_data"
                    s.put_item(it)
                    s.hdel(f"{P}:open", it["id"])
                    nodata += 1
        return {"open": len(raw), "due": len(due), "done": done, "no_data": nodata}


    # ───────────────────────────── анализ ─────────────────────────────
    def load_all(deps: HubDeps, days: int) -> list[dict]:
        """Элементы за период вместе с производными метриками (m) и путём (path)."""
        s = HStore(deps.get_redis)
        cost = deps.cost_pct()
        out = []
        for day in _days_back(days):
            paths = s.paths_day(day)
            for it in s.items_day(day):
                path = parse_path(paths.get(it["id"], ""))
                it["_path"] = path
                it["_m"] = evaluate_item(it, path, cost) if path else {}
                out.append(it)
        return out


    def _avg(xs):
        xs = [x for x in xs if x is not None]
        return (sum(xs) / len(xs)) if xs else None


    def _rate(xs):
        xs = [x for x in xs if x is not None]
        return (100.0 * sum(1 for x in xs if x) / len(xs)) if xs else None


    def group_stats(rows: list[dict]) -> dict:
        done = [r for r in rows if r.get("_m")]
        ys = [r["_m"] for r in done if "ysA_R" in r["_m"]]
        own = [r["_m"] for r in done if "own_first" in r["_m"]]
        return {
            "n": len(rows), "n_done": len(done),
            "mfe": _avg([r["_m"].get("mfe_pct") for r in done]), "mae": _avg([r["_m"].get("mae_pct") for r in done]),
            "n_ys": len(ys),
            "ysA_R": _avg([m["ysA_R"] for m in ys]), "ysB_R": _avg([m.get("ysB_R") for m in ys]),
            "ysA_tp": _rate([m["ysA_res"] == "tp" for m in ys]), "ysA_sl": _rate([m["ysA_res"] == "sl" for m in ys]),
            "n_own": len(own),
            "own_tp1": _rate([m["own_tp1_before_sl"] for m in own]),
            "own_tp2": _rate([m["own_tp2_before_sl"] for m in own if m.get("own_tp2_before_sl") is not None]),
            "own_tp3": _rate([m["own_tp3_before_sl"] for m in own if m.get("own_tp3_before_sl") is not None]),
            "own_sl": _rate([m["own_first"] == "sl" for m in own]),
            "own_quick_sl": _rate([m["own_quick_sl"] for m in own]),
            "R_tp1": _avg([m.get("own_R_tp1") for m in own]), "R_tp2": _avg([m.get("own_R_tp2") for m in own]),
            "R_lad": _avg([m.get("own_R_ladder") for m in own]),
        }


    def _fx(v, fmt="{:+.2f}", dash="н/д"):
        return dash if v is None else fmt.format(v)


    def _pct(v):
        return "н/д" if v is None else f"{v:.0f}%"


    def fmt_group(name: str, g: dict) -> str:
        warn = " ⚠мало" if g["n_done"] < MIN_N else ""
        s = f"{name}: n={g['n']} (с исходом {g['n_done']}){warn}"
        if g["n_done"]:
            s += (f"\n   линейка YS-A {_fx(g['ysA_R'])}R · YS-B {_fx(g['ysB_R'])}R (TP {_pct(g['ysA_tp'])}/SL {_pct(g['ysA_sl'])})"
                  f" · MFE {_fx(g['mfe'], '{:.2f}')}% / MAE {_fx(g['mae'], '{:.2f}')}%")
        if g["n_own"]:
            s += (f"\n   своя геометрия: до TP1 {_pct(g['own_tp1'])}, до TP2 {_pct(g['own_tp2'])}, до TP3 {_pct(g['own_tp3'])},"
                  f" SL первым {_pct(g['own_sl'])} (быстрый <30м {_pct(g['own_quick_sl'])})"
                  f"\n   ожидание: TP1-only {_fx(g['R_tp1'])}R · TP2-only {_fx(g['R_tp2'])}R · лесенка {_fx(g['R_lad'])}R")
        return s


    def _bucket(v, edges, labels):
        if v is None:
            return "н/д"
        for e, lab in zip(edges, labels):
            if v < e:
                return lab
        return labels[-1]


    def build_summary(deps: HubDeps, days: int = 14, full: bool = True) -> str:
        rows = load_all(deps, days)
        s = HStore(deps.get_redis)
        L: list[str] = []
        L.append(f"📊 СТАТИСТИКА ДВИЖКОВ · {VERSION} · за {days} дн.")
        L.append(f"Издержки: {deps.cost_pct():.2f}% на круг. Линейка YS: SL=1 ATR, TP=1.5/2.5 ATR. ⚠мало = меньше {MIN_N} исходов.")
        L.append("")
        # --- сравнение движков
        L.append("═ СРАВНЕНИЕ ДВИЖКОВ (то, что реально ушло в чат) ═")
        engines = sorted({r["engine"] for r in rows if r["kind"] == "sent"})
        if not engines:
            L.append("Отправленных сигналов с историей пока нет.")
        for e in engines:
            L.append(fmt_group(f"[{e}]", group_stats([r for r in rows if r["engine"] == e and r["kind"] == "sent"])))
        L.append("")
        # --- воронка v1 и «что стоит фильтр»
        v1c = [r for r in rows if r["engine"] == "v1" and r["kind"] == "cand"]
        L.append("═ ЧТО ОТСЕКАЮТ ФИЛЬТРЫ v1 (все кандидаты с направлением) ═")
        if v1c:
            ref = group_stats([r for r in v1c if r["stage"] == "tech_pass"])
            L.append(fmt_group("прошли тех. гейты (tech_pass)", ref))
            tp_all = [r for r in v1c if r["stage"] == "tech_pass"]
            g_sent = group_stats([r for r in tp_all if r.get("sent_id")])
            g_not = group_stats([r for r in tp_all if not r.get("sent_id")])
            L.append(fmt_group("   ↳ из них УШЛО в чат", g_sent))
            L.append(fmt_group("   ↳ из них НЕ ушло (5m-триггер / цена убежала / AI-новости / дубль / квота)", g_not))
            if (g_not["n_done"] >= MIN_N and g_sent["n_done"] >= MIN_N and g_not["ysA_R"] is not None
                    and g_sent["ysA_R"] is not None and g_not["ysA_R"] >= g_sent["ysA_R"]):
                L.append("   ⚠ ПОЗДНИЕ ФИЛЬТРЫ (после тех. гейтов) РЕЖУТ НЕ ХУЖЕ ТЕХ, ЧТО ПРОШЛИ - проверить 5m-триггер/chase/AI-вето")
            keys = sorted({(r["stage"], r["reason"]) for r in v1c if r["stage"] != "tech_pass"})
            for st, rs in keys:
                g = group_stats([r for r in v1c if r["stage"] == st and r["reason"] == rs])
                nm = deps.funnel_names.get(rs, rs) if rs else st
                L.append(fmt_group(f"отсечены: {st}/{nm}", g))
                if (g["n_done"] >= MIN_N and ref["n_done"] >= MIN_N and g["ysA_R"] is not None and ref["ysA_R"] is not None
                        and g["ysA_R"] >= ref["ysA_R"]):
                    L.append("   ⚠ ЭТОТ ФИЛЬТР ОТСЕКАЕТ НЕ ХУЖЕ ТЕХ, КТО ПРОШЁЛ - кандидат на ослабление/удаление")
        else:
            L.append("Кандидатов пока нет.")
        L.append("")
        # --- признаки: что предсказывает исход (по ВСЕМ кандидатам v1)
        if v1c and full:
            L.append("═ ПРИЗНАКИ v1 → исход (по ВСЕМ кандидатам, линейка YS-A) ═")
            specs = [
                ("RVOL", lambda r: _bucket((r["f"] or {}).get("rvol"), (1.0, 1.5, 2.0), ("<1.0", "1.0-1.5", "1.5-2.0", "2.0+"))),
                ("ext_vwap (ATR, по направлению сделки)", lambda r: _bucket((r["f"] or {}).get("ext_vwap"), (0.0, 0.5, 1.2), ("<0", "0-0.5", "0.5-1.2", "1.2+"))),
                ("катализатор", lambda r: "есть" if (r["f"] or {}).get("has_cat") else "нет"),
                ("час МСК", lambda r: f"{int(r['hour']):02d}"),
                ("ликвидность", lambda r: str((r["f"] or {}).get("liq") or "н/д")),
            ]
            for title, fn_ in specs:
                L.append(f"{title}:")
                buckets: dict[str, list] = {}
                for r in v1c:
                    buckets.setdefault(fn_(r), []).append(r)
                for b in sorted(buckets):
                    g = group_stats(buckets[b])
                    if g["n_done"]:
                        L.append(f"   {b}: n={g['n_done']}{' ⚠' if g['n_done'] < MIN_N else ''} · YS-A {_fx(g['ysA_R'])}R · MFE {_fx(g['mfe'], '{:.2f}')}%")
            L.append("")
        # --- v2: score
        v2c = [r for r in rows if r["engine"] == "v2" and r["kind"] == "cand"]
        if v2c and full:
            L.append("═ v2: score → исход (линейка YS-A) ═")
            buckets = {}
            for r in v2c:
                sc = (r["f"] or {}).get("score_v2")
                buckets.setdefault(_bucket(sc, (60, 65, 70, 75, 80), ("<60", "60-65", "65-70", "70-75", "75-80", "80+")), []).append(r)
            for b in sorted(buckets):
                g = group_stats(buckets[b])
                if g["n_done"]:
                    L.append(f"   score {b}: n={g['n_done']}{' ⚠' if g['n_done'] < MIN_N else ''} · YS-A {_fx(g['ysA_R'])}R")
            L.append("")
        # --- воронка по движкам (персистентная)
        L.append("═ ВОРОНКА (счётчики за период) ═")
        fun: dict[str, dict[str, int]] = {}
        for day in _days_back(days):
            for k, v in s.hgetall(f"{P}:f:{day}").items():
                try:
                    eng, key, _h = k.split("|")
                    fun.setdefault(eng, {})
                    fun[eng][key] = fun[eng].get(key, 0) + int(v)
                except Exception:
                    continue
        for eng in sorted(fun):
            parts = [f"{deps.funnel_names.get(k.replace('cut_', ''), k)} {v}" if k.startswith("cut_") else f"{k} {v}"
                     for k, v in sorted(fun[eng].items(), key=lambda kv: -kv[1])]
            L.append(f"[{eng}] " + ", ".join(parts))
        if not fun:
            L.append("пока пусто")
        L.append("")
        # --- проверка полноты
        no_data = sum(1 for r in rows if r.get("status") == "no_data")
        openn = sum(1 for r in rows if r.get("status") == "open")
        L.append(f"Служебное: элементов {len(rows)}, ждут окна исхода {openn}, без данных {no_data}.")
        return "\n".join(L)


    # ───────────────────────────── выгрузка ─────────────────────────────
    _ITEM_COLS = ["id", "engine", "kind", "ticker", "dir", "tf", "day", "ts", "hour", "stage", "reason", "entry", "atr_pct",
                  "ys_atr_pct", "sl", "tp1", "tp2", "tp3", "status", "cfg", "sent_id", "end"]


    def _csv(rows: list[dict], cols: list[str]) -> bytes:
        buf = io.StringIO()
        w = csv.DictWriter(buf, fieldnames=cols, extrasaction="ignore")
        w.writeheader()
        w.writerows(rows)
        return buf.getvalue().encode("utf-8-sig")


    def build_export(deps: HubDeps, days: int = 21) -> bytes:
        rows = load_all(deps, days)
        s = HStore(deps.get_redis)
        flat: list[dict] = []
        fcols: list[str] = []
        mcols: list[str] = []
        for r in rows:
            d = {k: r.get(k) for k in _ITEM_COLS}
            for k, v in (r.get("f") or {}).items():
                d[f"f_{k}"] = v
                if f"f_{k}" not in fcols:
                    fcols.append(f"f_{k}")
            for k, v in (r.get("_m") or {}).items():
                d[f"m_{k}"] = v
                if f"m_{k}" not in mcols:
                    mcols.append(f"m_{k}")
            flat.append(d)
        cols = _ITEM_COLS + sorted(fcols) + sorted(mcols)
        paths_rows = []
        for day in _days_back(days):
            for k, v in s.paths_day(day).items():
                paths_rows.append({"id": k, "day": day, "path_fav_adv_close_bp": v})
        fun_rows = []
        for day in _days_back(days):
            for k, v in s.hgetall(f"{P}:f:{day}").items():
                try:
                    eng, key, h = k.split("|")
                    fun_rows.append({"day": day, "engine": eng, "key": key, "hour": h, "n": int(v)})
                except Exception:
                    continue
        cfgs = {}
        for h, v in s.hgetall(f"{P}:cfg").items():
            try:
                cfgs[h] = json.loads(v)
            except Exception:
                continue
        legacy = []
        try:
            for e in deps.legacy_outcomes() or []:
                d = {k: v for k, v in e.items() if k != "decision_log"}
                d["decision_log"] = json.dumps(e.get("decision_log", []), ensure_ascii=False)
                legacy.append(d)
        except Exception as e:
            logger.debug(f"sh legacy: {e}")
        lcols: list[str] = []
        for d in legacy:
            for k in d:
                if k not in lcols:
                    lcols.append(k)
        meta = {
            "version": VERSION, "exported_at": datetime.now(timezone.utc).isoformat(timespec="seconds"), "days": days,
            "items": len(rows), "cost_pct_round": deps.cost_pct(), "fee_pct_side": deps.fee_now(),
            "yardstick": {"A": {"sl_atr": YS_A[0], "tp_atr": YS_A[1]}, "B": {"sl_atr": YS_B[0], "tp_atr": YS_B[1]},
                          "atr_estimate": "mean 5m (high-low)/close over 90min before entry * 1.7"},
            "settings_now_hash": settings_hash(deps),
        }
        readme = f"""ВЫГРУЗКА СТАТИСТИКИ MOEX-БОТА ({VERSION})
    Отправьте этот ZIP целиком.

    summary.txt        - готовая сводка: сравнение движков, что режут фильтры, признаки -> исход, воронка.
    items.csv          - ВСЕ элементы: сигналы (kind=sent) и кандидаты, включая отклонённые (kind=cand), с признаками f_*
                         и метриками m_* (линейка YS и собственная геометрия: до TP1/TP2/TP3, SL первым, R после издержек).
    paths.csv          - путь цены 5m после входа: "fav,adv,close;..." в сотых долях % (по направлению сделки).
                         По нему можно пересчитать ЛЮБУЮ политику SL/TP.
    funnel.csv         - счётчики воронки по дням/движкам/причинам/часам.
    legacy_outcomes.csv- исходы старого трекера бота (первое касание SL/TP) - для сверки.
    pb1_setups.csv     - теневой движок отката: все сетапы с признаками, гейтами и исходами в R.
    settings_history.json - снимки настроек по хэшу (колонка cfg в items.csv): что менялось и когда.
    meta.json          - версия, издержки, определение линейки.

    Движки: v1 (основной), v2 (shadow, баллы), pb1 (shadow, откат), news (новостные предложения), futures.
    kind=sent - ушло в чат; kind=cand - кандидат (stage/reason говорят, на чём отсечён).
    Конфликт SL/TP внутри одной свечи считается как SL. Окно исхода - как у основного трекера (до 240 мин / конца сессии).
    """
        bio = io.BytesIO()
        with zipfile.ZipFile(bio, "w", zipfile.ZIP_DEFLATED) as z:
            z.writestr("README.txt", readme)
            z.writestr("summary.txt", build_summary(deps, days, full=True))
            z.writestr("items.csv", _csv(flat, cols))
            z.writestr("paths.csv", _csv(paths_rows, ["id", "day", "path_fav_adv_close_bp"]))
            z.writestr("funnel.csv", _csv(fun_rows, ["day", "engine", "key", "hour", "n"]))
            z.writestr("legacy_outcomes.csv", _csv(legacy, lcols) if legacy else b"")
            if deps.pb_csv:
                try:
                    z.writestr("pb1_setups.csv", deps.pb_csv())
                except Exception as e:
                    z.writestr("pb1_setups.csv", f"error: {e}")
            z.writestr("settings_history.json", json.dumps(cfgs, ensure_ascii=False, indent=1, default=str))
            z.writestr("meta.json", json.dumps(meta, ensure_ascii=False, indent=1))
        return bio.getvalue()

    import types as _types
    return _types.SimpleNamespace(**{k: v for k, v in locals().items() if not k.startswith('__')})

try:
    _sh = _build_stats_hub()
    _SH_DEPS = _sh.HubDeps(
        get_redis=_get_redis,
        figi_of=lambda t: (MOEX_STOCKS.get(t) or FUTURES.get(t) or ("",))[0],
        fetch_candles=lambda figi, iv, lim, dt_from=None, dt_to=None:
            fetch_candles_tinkoff(figi, iv, lim, dt_from_arg=dt_from, dt_to_arg=dt_to),
        get_settings=lambda: dict(get_bot_settings()),
        window_end=lambda ts: _outcome_window_end(ts),
        legacy_outcomes=lambda: _lrange_log(RK_OUTCOME_STATS, 2000),
        pb_csv=lambda: (_pb.csv_bytes(_PB_DEPS) if (_pb is not None and _PB_DEPS is not None) else b""),
        fee_pct=lambda: float(get_bot_settings().get("autotrade_fee_pct", 0.05) or 0.05),
    )
except Exception as _sh_err:          # бот продолжит работать без единой статистики
    _sh = None
    _SH_DEPS = None
    logger.warning(f"stats_hub не подключён: {_sh_err}")


def _sh_ready() -> bool:
    if _sh is None or _SH_DEPS is None:
        return False
    _SH_DEPS.funnel_names = FUNNEL_NAMES          # определён ниже по файлу - подставляем в рантайме
    return True


def _sh_on_signal(signal_id, data):
    if _sh_ready():
        _sh.record_signal(_SH_DEPS, signal_id, data)


def _sh_candidate(tf, r):
    if _sh_ready():
        _sh.record_v1_candidate(_SH_DEPS, tf, r)


def _sh_funnel(engine, key, n=1):
    if _sh_ready():
        _sh.funnel_inc(_SH_DEPS, engine, key, n)


def _sh_v2_scan(results):
    if _sh_ready():
        _sh.record_v2_scan(_SH_DEPS, results, SHADOW_V2_SCORE_THRESHOLD)


def _sh_offer_pending(engine, key):
    """Торговое предложение (news / futures) из _pending_trades - в общую статистику."""
    t = _pending_trades.get(key)
    if t and _sh_ready():
        _sh.record_offer(_SH_DEPS, engine, t["ticker"], t["direction"], t.get("entry"),
                         sl=t.get("sl"), tp1=t.get("tp1"), tp2=t.get("tp2"), tp3=t.get("tp3"))


def _sh_pb_trigger(rec, oc):
    """Подтверждение сетапа отката (pb1) - в общую статистику (вход = закрытие триггерной свечи 5m)."""
    if not _sh_ready():
        return
    ts = pd.Timestamp(oc["trigger_ts"]).to_pydatetime() + timedelta(minutes=5)
    f = rec.get("feat") or {}
    _sh.record_offer(_SH_DEPS, "pb1", rec["ticker"], rec["dir"].upper(), oc["entry"], sl=oc.get("sl"), tp1=oc.get("tp"),
                     atr_pct=f.get("atr15_pct"),
                     features={"leg_atr": f.get("leg_atr"), "depth": f.get("depth_max_obs"),
                               "pb_vol_ratio": f.get("pb_vol_ratio"), "dist_vwap_atr": f.get("dist_vwap_atr"),
                               "rr": oc.get("rr"), "risk_bps": oc.get("risk_bps")}, now=ts)


async def run_stats_hub(app):
    """Раз в 5 минут: оценка исходов (путь цены 5m) для сигналов и кандидатов всех движков."""
    if _sh_ready():
        await _sh.evaluate_cycle(_SH_DEPS)


def _chunks(text: str, limit: int = 3800):
    cur = ""
    for line in text.split("\n"):
        if len(cur) + len(line) + 1 > limit and cur:
            yield cur
            cur = ""
        cur += line + "\n"
    if cur.strip():
        yield cur


@admin_only
async def cmd_compare(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/compare [дней] - сравнение движков, что режут фильтры, воронка (кратко). Полная версия - /export_all."""
    if not _sh_ready():
        await update.message.reply_text("stats_hub не подключён.")
        return
    try:
        days = int(context.args[0]) if context.args else 14
    except Exception:
        days = 14
    text = await asyncio.to_thread(_sh.build_summary, _SH_DEPS, days, False)
    for part in _chunks(text):
        await update.message.reply_text(part)


@admin_only
async def cmd_export_all(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/export_all [дней] - ZIP со всей статистикой всех движков: скачать и прислать на разбор."""
    if not _sh_ready():
        await update.message.reply_text("stats_hub не подключён.")
        return
    try:
        days = int(context.args[0]) if context.args else 21
    except Exception:
        days = 21
    await update.message.reply_text("⏳ Собираю выгрузку...")
    data = await asyncio.to_thread(_sh.build_export, _SH_DEPS, days)
    bio = io.BytesIO(data)
    bio.name = f"moex_stats_{msk_now().strftime('%Y%m%d_%H%M')}.zip"
    await update.message.reply_document(
        document=bio, filename=bio.name,
        caption=f"📦 Статистика всех движков за {days} дн. ({len(data) // 1024} КБ). Пришли этот файл на разбор.")
# <<< stats_hub <<<

# >>> tls_check (обслуживание и диагностика TLS) >>>
_TLS_HOSTS = ["iss.moex.com", "www.moex.com", "apim.moex.com", "www.cbr.ru", "invest-public-api.tinkoff.ru",
              "www.interfax.ru", "tass.ru", "www.kommersant.ru", "www.vedomosti.ru", "smart-lab.ru", "1prime.ru",
              "www.finam.ru", "bcs-express.ru", "rssexport.rbc.ru", "ria.ru", "lenta.ru",
              "invest-public-api.tbank.ru", "sandbox-invest-public-api.tbank.ru", "sandbox-invest-public-api.tinkoff.ru"]
_tls_notified: dict = {}


async def run_tls_maintain(app):
    """Раз в 6 ч (при проблемах - раз в 15 мин): докачка промежуточных, проверка хостов, самолечение по AIA."""
    res = await asyncio.to_thread(_TLS.maintain, _TLS_HOSTS)
    if res is None:
        return
    healed = [r for r in res if r["healed"]]
    bad = [r for r in res if not r["ok"] and not r["err"].startswith("сеть:")]
    for r in healed:
        logger.info(f"TLS: {r['host']} вылечен, добавлены промежуточные: {r['healed']}")
    if not bad:
        logger.info(f"TLS: проверено хостов {len(res)}, проблем с сертификатами нет")
        return
    logger.warning("TLS: проблемы с сертификатами: " + "; ".join(f"{r['host']}: {r['hint']} ({r['err']})" for r in bad))
    new = [r for r in bad if time.time() - _tls_notified.get(r["host"], 0) > 12 * 3600]
    if new and ADMIN_CHAT_ID:
        for r in new:
            _tls_notified[r["host"]] = time.time()
        try:
            await app.bot.send_message(
                ADMIN_CHAT_ID,
                "🔐 TLS: не проходит проверка сертификата\n" + "\n".join(f"• {r['host']}: {r['hint']}" for r in new)
                + "\n\nДиагностика: /tlscheck")
        except Exception as e:
            logger.warning(f"TLS: уведомление админу не отправлено: {e}")


@admin_only
async def cmd_tlscheck(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """/tlscheck - проверка TLS по всем источникам бота с самолечением и понятной причиной."""
    await update.message.reply_text("🔐 Проверяю сертификаты источников...")
    dl = await asyncio.to_thread(_TLS.ensure_known_intermediates)
    res = await asyncio.to_thread(_TLS.check_hosts, _TLS_HOSTS, True)
    L = ["🔐 TLS-диагностика", "", "Доверенные сертификаты РФ в боте:"]
    for c in _TLS.describe():
        L.append(f"• {c['name']} · до {c.get('until', '?')} · {c['src']}")
    L.append("")
    L.append("Докачка известных промежуточных:")
    for k, v in dl.items():
        L.append(f"• {k}: {v}")
    L.append("")
    L.append("Источники:")
    for r in res:
        if r["ok"]:
            L.append(f"✅ {r['host']}" + (" (вылечен: промежуточный добавлен)" if r["healed"] else ""))
        else:
            L.append(f"❌ {r['host']}: {r['hint']}\n     {r['err'][:110]}")
    bad = [r for r in res if not r["ok"] and not r["err"].startswith("сеть:")]
    L.append("")
    L.append("Итог: всё в порядке ✅" if not bad else
             f"Итог: проблем {len(bad)}. Если пишет про промежуточный сертификат - положи в certs/ файл Sub CA 2024 "
             f"(russian_trusted_sub_ca_2024.pem) или пришли этот ответ на разбор.")
    for part in _chunks("\n".join(L)):
        await update.message.reply_text(part)
# <<< tls_check <<<



async def run_shadow_scanner_v2(app):
    """
    Второй, полностью независимый автоскан ТОЛЬКО по акциям (без фьючерсов,
    без памп/дамп детектора) на альтернативной системе скоринга v2. Пишет в
    тот же чат, явно помеченный как SHADOW - чтобы через недели/месяцы можно
    было сравнить через /outcome_stats, какой движок (v1 - гейты, v2 - баллы)
    реально даёт лучший винрейт/P&L, а не гадать. Реальных сделок не открывает.
    """
    global _last_shadow_v2_signals
    wl = load_watchlist()
    if not wl:
        return

    results = await asyncio.gather(*[compute_setup_score_v2(t) for t in wl], return_exceptions=True)
    _sh_v2_scan(results)
    candidates = []
    for res in results:
        if isinstance(res, Exception) or res is None:
            continue
        if res["score"] >= SHADOW_V2_SCORE_THRESHOLD:
            candidates.append(res)

    new_candidates = [c for c in candidates if f"{c['ticker']}_{c['direction']}" not in _last_shadow_v2_signals]
    if not new_candidates:
        return

    for c in new_candidates[:5]:
        _last_shadow_v2_signals.add(f"{c['ticker']}_{c['direction']}")
        if len(_last_shadow_v2_signals) > 300:
            _last_shadow_v2_signals = set(list(_last_shadow_v2_signals)[-150:])

        ticker, direction, score, price, atr = c["ticker"], c["direction"], c["score"], c["price"], c["atr"]
        signal_label = "🟩 LONG" if direction == "long" else "🟥 SHORT/ВЫХОД"
        try:
            fresh_candles = await fetch_candles_tinkoff(c["figi"], TF_MAP["15m"][0], TF_MAP["15m"][2])
            supports, resistances = find_support_resistance(fresh_candles, price, "15m")
        except Exception:
            supports, resistances = [], []
        sl_tp = calculate_sl_tp_stocks(signal_label, price, atr, supports, resistances)
        if not sl_tp:
            continue
        # v35: та же свежая цена и тот же запрет «догонки», что у v1
        _sig = {"ticker": ticker, "price": price, "atr_raw": atr, "tech_signal": signal_label,
                "supports": supports, "resistances": resistances, "pd_levels": None, "sl_tp": sl_tp}
        _ok_f, _ = await _refresh_signal_price(_sig, "LONG" if direction == "long" else "SHORT")
        if not _ok_f:
            _last_shadow_v2_signals.discard(f"{ticker}_{direction}")
            continue
        price, sl_tp = _sig["price"], _sig["sl_tp"]

        name = MOEX_STOCKS.get(ticker, ("", ticker, ""))[1]
        text = (
            f"🧪 <b>SHADOW v2 (эксперимент, НЕ сигнал к входу)</b>\n"
            f"{esc(ticker)} ({esc(name)}) - {'🟢 LONG' if direction=='long' else '🔴 SHORT'}\n"
            f"Score v2: {score}/100 (порог {SHADOW_V2_SCORE_THRESHOLD})\n"
            f"Цена: {fmt_price(price)} ₽\n"
            f"SL: {fmt_price(sl_tp.get('sl', 0))} | TP1: {fmt_price(sl_tp.get('tp1', 0))} | "
            f"TP2: {fmt_price(sl_tp.get('tp2', 0))} | TP3: {fmt_price(sl_tp.get('tp3', 0))}\n\n"
            f"<i>Альтернативная система скоринга, только для сравнения с основным "
            f"движком через /outcome_stats. Кнопки входа нет намеренно.</i>"
        )
        for chat_id in SCANNER_CHAT_IDS:
            try:
                await app.bot.send_message(chat_id, text, parse_mode="HTML")
            except Exception as e:
                logger.warning(f"Shadow v2 broadcast failed for {chat_id}: {e}")

        signal_id = f"shadowv2_{ticker}_{int(time.time())}"
        _pending_outcomes_add(signal_id, {
            "ticker": ticker, "tf": "15m",
            "direction": "LONG" if direction == "long" else "SHORT",
            "signal_ts": datetime.now(timezone.utc).isoformat(timespec="seconds"),
            "entry_price": price, "sl": sl_tp.get("sl", 0), "tp1": sl_tp.get("tp1", 0),
            "tp2": sl_tp.get("tp2", 0), "tp3": sl_tp.get("tp3", 0),
            "tech_score": score, "filter_status": "SHADOW_V2",
            "event_type": "", "figi": c["figi"],
            "decision_log": [], "ai_confidence": 0, "engine": "v2",
        })

# ───────── v35: ВХОД НА ОТКАТЕ ─────────
# Сетап (тренд+объём) есть, но цена уже убежала от VWAP/EMA или свеча закрыта у экстремума -
# вместо входа в догонку ставим тикер под наблюдение на pullback_ttl_min минут. Когда цена
# вернулась к EMA9 и свеча дала отскок - выдаём сигнал (по более выгодной цене).
_pullback_watch: dict = {}

def _register_pullback_watch(r: dict) -> None:
    st = get_bot_settings()
    if not int(st.get("pullback_enabled", 1) or 0):
        return
    direction = (r.get("gates_summary") or {}).get("direction")
    if direction not in ("long", "short"):
        return
    key = f"{r['ticker']}_{direction}"
    now = time.time()
    w = _pullback_watch.get(key)
    if w and w["expires"] > now:
        return  # уже наблюдаем - окно не продлеваем
    ttl = max(15.0, float(st.get("pullback_ttl_min", 45) or 45))
    _pullback_watch[key] = {"ticker": r["ticker"], "direction": direction,
                            "created": now, "expires": now + ttl * 60, "price": r.get("price", 0), "cat": r.get("catalyst")}
    logger.info(f"pullback watch: {r['ticker']} {direction} (импульс {fmt_price(r.get('price', 0))}), ждём откат {ttl:.0f} мин")

async def _check_pullback_watch(mode_cfg: dict, valid: set) -> list:
    now = time.time()
    hits = []
    for key, w in list(_pullback_watch.items()):
        if w["expires"] <= now or w["ticker"] not in valid:
            _pullback_watch.pop(key, None)
            continue
        if now - w["created"] < 600:   # оцениваем начиная со следующей закрытой свечи
            continue
        try:
            r = await analyze_stock(w["ticker"], "15m", mode_cfg, run_ai=False, pullback_dir=w["direction"])
        except Exception as e:
            logger.debug(f"pullback analyze {w['ticker']}: {e}")
            continue
        if not r or "error" in r:
            continue
        sig = r.get("tech_signal", "")
        if "LONG" in sig or "SHORT" in sig:
            r["pullback_entry"] = True
            r["catalyst"] = w.get("cat")
            r["pullback_from_price"] = w.get("price", 0)
            _pullback_watch.pop(key, None)
            hits.append(r)
    return hits


async def _run_scan(tickers: list[str], tf: str, mode_cfg: dict,
                    progress_cb=None, exclude_low_liquidity: bool = False,
                    record_stats: bool = False) -> tuple[list, list, list, dict]:
    long_sigs, short_sigs, watch_sigs = [], [], []
    # Фильтруем только известные боту тикеры (отсеиваем мёртвые/невалидные)
    valid_tickers = [t for t in tickers if t in MOEX_STOCKS or t in FUTURES]
    skipped = len(tickers) - len(valid_tickers)
    if skipped:
        logger.warning(f"_run_scan: {skipped} тикеров пропущено (нет в MOEX_STOCKS/FUTURES)")
    tickers = valid_tickers
    total = len(tickers)
    failed_count = 0

    tasks = [_analyze_with_semaphore(t, tf, mode_cfg) for t in tickers]
    results = await asyncio.gather(*tasks, return_exceptions=True)

    pullback_hits = []
    if tf == "15m" and int(get_bot_settings().get("pullback_enabled", 1) or 0):
        try:
            pullback_hits = await _check_pullback_watch(mode_cfg, set(tickers))
        except Exception as _pb_err:
            logger.warning(f"pullback watch: {_pb_err}")

    for i, r in enumerate(results):
        if isinstance(r, Exception) or not r or "error" in r:
            failed_count += 1
            continue
        sig = r["tech_signal"]
        _funnel_from_result(r)
        if record_stats:
            _sh_candidate(tf, r)
        if tf == "15m" and (r.get("gates_summary") or {}).get("pullback_candidate"):
            _register_pullback_watch(r)
        if "Время входа вышло" in r.get("final_signal", ""):
            continue
        
        if exclude_low_liquidity and r.get("liquidity_tier") == "low":
            continue
        if sig == "🟩 LONG":
            long_sigs.append(r)
        elif sig == "🟥 SHORT/ВЫХОД":
            short_sigs.append(r)
        elif r["tech_score"] >= 52:
            watch_sigs.append(r)
        if progress_cb and i > 0 and i % 10 == 0:
            await progress_cb(i, total)

    # v35: сигналы «входа на откате» - в общий список (дубли по тикеру отбрасываем)
    for pr in pullback_hits:
        if exclude_low_liquidity and pr.get("liquidity_tier") == "low":
            continue
        if "Время входа вышло" in pr.get("final_signal", ""):
            continue
        if pr["tech_signal"] == "🟩 LONG" and pr["ticker"] not in {x["ticker"] for x in long_sigs}:
            long_sigs.append(pr)
        elif pr["tech_signal"] == "🟥 SHORT/ВЫХОД" and pr["ticker"] not in {x["ticker"] for x in short_sigs}:
            short_sigs.append(pr)

    # v35: шорты по режиму IMOEX (по реальным сделкам LONG 67% vs SHORT 27% при бычьем рынке)
    _sm = int(get_bot_settings().get("shorts_regime_mode", 2) or 0)
    if _sm > 0 and short_sigs:
        _kept = []
        for r in short_sigs:
            _reg = (r.get("imoex_regime") or {}).get("regime", "neutral")
            if (_reg == "bear") if _sm >= 2 else (_reg != "bull"):
                _kept.append(r)
            else:
                logger.info(f"SHORT {r['ticker']} отфильтрован: режим IMOEX={_reg} (shorts_regime_mode={_sm})")
        short_sigs = _kept

    long_sigs.sort(key=lambda x: -x["tech_score"])
    short_sigs.sort(key=lambda x: -x["tech_score"])

    # 🟢 SETUP (15m) + TRIGGER (5m): 15m-гейты выше уже определили, что
    # ситуация в принципе подходящая (сетап). Но закрытие 15m-свечи -
    # не то же самое, что точка входа прямо сейчас: между двумя сканами
    # (каждые 10 минут) сетап мог быть готов уже 5-14 минут назад, и часть
    # движения уже прошла мимо. Проверяем на 5m, есть ли реальный триггер
    # входа (пробой локального экстремума или объёмный импульс) именно
    # сейчас. Применяется только когда сканируем на 15m (сам сетап) - для
    # старших ТФ (1h/4h) эта логика не подходит, там своя механика входа.
    if tf == "15m" and (long_sigs or short_sigs):
        candidates = [(r, "long") for r in long_sigs] + [(r, "short") for r in short_sigs]
        async def _trig(r, d):
            if r.get("pullback_entry"):   # у входа на откате свой триггер - отскок уже подтверждён
                return {"triggered": True, "reason": "вход на откате: отскок от EMA9 подтверждён"}
            return await check_5m_trigger(r["ticker"], d)
        trigger_results = await asyncio.gather(
            *[_trig(r, d) for r, d in candidates],
            return_exceptions=True
        )
        confirmed_long, confirmed_short = [], []
        for (r, d), tr in zip(candidates, trigger_results):
            if isinstance(tr, Exception):
                tr = {"triggered": True, "reason": f"ошибка проверки: {tr}"}
            r["trigger_check"] = tr
            if tr["triggered"]:
                (confirmed_long if d == "long" else confirmed_short).append(r)
            else:
                # Сетап подтверждён (прошёл все гейты 15m), но точки входа
                # ещё нет - не выбрасываем совсем, а переводим в watch_sigs,
                # это честнее чем полная тишина: "почти сигнал" видно в /scan.
                r["setup_ready"] = True
                watch_sigs.append(r)
        long_sigs, short_sigs = confirmed_long, confirmed_short

    _scanner_state["last_scan_ts"] = time.time()
    logger.info(f"scan {tf}: тикеров {total}, сбоев {failed_count}, long {len(long_sigs)}, short {len(short_sigs)}, "
                f"pullback-вотчей {len(_pullback_watch)}, data_fail={_data_fail_counts}")
    scan_stats = {
        "total": total,
        "failed": failed_count,
        "failed_pct": (failed_count / total * 100) if total else 0,
    }
    return long_sigs, short_sigs, watch_sigs, scan_stats

async def cmd_scan(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    mode_cfg = TRADE_MODES[get_user_state(chat_id)["mode"]]
    tf = get_user_state(chat_id)["tf"]
    wl = load_watchlist()
    if not wl:
        await update.message.reply_text("Ватчлист пуст. Добавьте тикеры через /add или /add_all")
        return

    msg = await update.message.reply_text(f"🔍 Сканирую рынок [{tf}]... Найдено: {len(wl)} активов.", parse_mode="HTML")

    async def progress(done, total):
        try:
            await msg.edit_text(f"🔍 Сканирование рынка... {done}/{total} инструментов [{tf}]", parse_mode="HTML")
        except Exception:
            pass

    long_sigs, short_sigs, watch_sigs, scan_stats = await _run_scan(wl, tf, mode_cfg, progress)
    ts = msk_now().strftime("%d.%m.%Y %H:%M")

    if scan_stats["failed_pct"] >= 50:
        await msg.edit_text(
            f"⚠️ <b>Не удалось получить данные по {scan_stats['failed']} из "
            f"{scan_stats['total']} тикеров.</b>\n"
            f"Похоже на сбой сети или API Tinkoff - попробуй ещё раз через минуту.\n"
            f"<i>{ts}</i>",
            parse_mode="HTML"
        )
        return

    if not long_sigs and not short_sigs:
        # 🟢 Раньше при "не найдено" не было видно ни какой режим реально
        # применился, ни насколько рынок был близко к сигналу - непонятно,
        # это реально тихий рынок или скан не туда смотрит. Теперь
        # показываем лучший "почти сигнал" из watch_sigs (score>=52, но не
        # прошёл все гейты) - если он есть и близко к порогу, значит скан
        # работает штатно, просто рынок пока не дотягивает.
        extra = ""
        if watch_sigs:
            # Сетапы, готовые ждать только триггер 5m, интереснее чем те,
            # что вообще не прошли гейты 15m - показываем их в приоритете.
            setup_ready = [s for s in watch_sigs if s.get("setup_ready")]
            best = max(setup_ready, key=lambda x: x["tech_score"]) if setup_ready \
                else max(watch_sigs, key=lambda x: x["tech_score"])
            best_dir = best.get("gates_summary", {}).get("direction", "")
            best_dir_label = "🟢 LONG" if best_dir == "long" else ("🔴 SHORT" if best_dir == "short" else "")
            if best.get("setup_ready"):
                trig = best.get("trigger_check", {})
                extra = (f"\n\n⏳ Сетап готов, жду точку входа: <b>{esc(best['ticker'])}</b> "
                         f"({best_dir_label}, score {best['tech_score']}) - все гейты 15m пройдены, "
                         f"но на 5m ещё нет триггера ({esc(trig.get('reason', ''))})")
            else:
                extra = (f"\n\nБлиже всего к сигналу: <b>{esc(best['ticker'])}</b> "
                         f"({best_dir_label}, score {best['tech_score']}) - не прошёл все гейты.")
        await msg.edit_text(
            f"😶 <b>Интрадей-сигналов на таймфрейме {tf} не обнаружено.</b>\n"
            f"Режим: {esc(mode_cfg['label'])}{extra}\n<i>{ts}</i>",
            parse_mode="HTML")
        return

    lines = [
        f"🔍 <b>СКАНЕР РЫНКА MOEX</b> | {esc(mode_cfg['label'])} | {tf}",
        f"<i>Интрадей-сессия | {ts}</i>",
        "",
    ]
    if long_sigs:
        lines.append("🟩 <b>СИГНАЛЫ НА ПОКУПКУ:</b>")
        for s in long_sigs[:5]:
            lines.append(_format_scan_row(s))
            lines.append("")
    if short_sigs:
        lines.append("🟥 <b>СИГНАЛЫ НА ВЫХОД:</b>")
        for s in short_sigs[:5]:
            lines.append(_format_scan_row(s))
            lines.append("")

    kb = []
    for s in (long_sigs + short_sigs):  
        sl_tp     = s.get("sl_tp", {})
        direction = "LONG" if "LONG" in s["tech_signal"] else "SHORT"
        row = [InlineKeyboardButton(
            f"📊 {s['ticker']}", callback_data=f"analyze_{s['ticker']}_{tf}")]
        if sl_tp and sl_tp.get("sl"):
            p  = s["price"]; sl = sl_tp.get("sl",0)
            t1 = sl_tp.get("tp1",0); t2 = sl_tp.get("tp2",0); t3 = sl_tp.get("tp3",0)
            key = _gen_pending_key()
            _cleanup_pending_trades()
            _pending_trades[key] = {"ticker": s["ticker"], "direction": direction,
                                    "entry": p, "sl": sl, "tp1": t1, "tp2": t2, "tp3": t3,
                                    "ts": time.time()}
            row.append(InlineKeyboardButton(
                f"✅ {direction}",
                callback_data=f"enter2_{key}"
            ))
        kb.append(row)

    await msg.edit_text("\n".join(lines), parse_mode="HTML",
                        reply_markup=InlineKeyboardMarkup(kb) if kb else None)

async def cmd_mode(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    cur_mode = get_user_state(chat_id)["mode"]
    kb = [[
        InlineKeyboardButton(
            f"{'✅ ' if m == cur_mode else ''}{TRADE_MODES[m]['label']}",
            callback_data=f"mode_{m}"
        ) for m in TRADE_MODES
    ]]
    await update.message.reply_text(
        f"⚙️ Режим чувствительности: <b>{TRADE_MODES[cur_mode]['label']}</b>\n\n"
        "Режим сдвигает пороги 3 гейтов (тренд/объём/качество входа) относительно "
        "базовых значений для эшелона бумаги:\n"
        "🟢 LOW - пороги строже (+10..+15), сигналов меньше, но чище\n"
        "🟡 MID - базовые пороги эшелона без изменений\n"
        "🔴 HARD - пороги мягче (-10..-15), сигналов больше, риск шума выше\n\n"
        "<i>Применяется и к автоскану (сигналы в реальном времени), и к /analyze.</i>",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb),
    )

async def cmd_tf(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    cur_tf = get_user_state(chat_id)["tf"]
    tfs = ["5m", "15m", "1h", "4h", "1d"]
    kb = [[
        InlineKeyboardButton(
            f"{'✅ ' if t == cur_tf else ''}{t}",
            callback_data=f"tf_{t}"
        ) for t in tfs
    ]]
    await update.message.reply_text(
        f"⏱ Рабочий таймфрейм: <b>{cur_tf}</b>\n"
        "Фьючерсы не переносятся. Акции в плюсе могут переноситься на следующую сессию.",
        parse_mode="HTML", reply_markup=InlineKeyboardMarkup(kb),
    )

async def callback_handler(update: Update, context: ContextTypes.DEFAULT_TYPE):
    query = update.callback_query
    data = query.data
    chat_id = query.message.chat_id

    if data.startswith("mode_"):
        await query.answer()
        mode = data.split("_")[1]
        set_user_state(chat_id, mode=mode)
        # 🟢 Раньше run_scanner_broadcast/run_futures_broadcast были жёстко
        # прописаны на TRADE_MODES["mid"] - выбор режима здесь влиял только
        # на ручной /analyze, а на реальный поток автосигналов вообще не
        # влиял. Теперь /mode двигает и автоскан.
        set_scan_mode(mode)
        await query.edit_message_text(
            f"✅ Режим изменен на: <b>{TRADE_MODES[mode]['label']}</b>\n"
            f"<i>Применяется и к автоскану (сигналы в реальном времени), и к /analyze.</i>",
            parse_mode="HTML")

    elif data == "setcfg_reset":
        if not _settings_allowed(chat_id, None):
            await query.answer("⛔ Только администратор", show_alert=True)
            return
        await query.answer()
        reset_bot_settings()
        await query.edit_message_text(
            "↩️ Все настройки сброшены к дефолтным значениям.\n"
            "Открой /settings чтобы посмотреть текущие."
        )

    elif data.startswith("setcfg_"):
        key = data[len("setcfg_"):]
        if not _settings_allowed(chat_id, key):
            await query.answer("⛔ Только администратор", show_alert=True)
            return
        await query.answer()
        if key not in BOT_SETTINGS_DEFAULTS:
            await query.edit_message_text("❌ Неизвестная настройка.")
        else:
            label   = BOT_SETTINGS_LABELS.get(key, key)
            current = get_bot_settings()[key]
            default = BOT_SETTINGS_DEFAULTS[key]
            context.chat_data["awaiting_setting"]    = key
            context.chat_data["awaiting_setting_ts"] = time.time()
            await query.edit_message_text(
                f"✏️ <b>{label}</b>\n"
                f"Текущее значение: <b>{current}</b> (дефолт: {default})\n\n"
                f"Отправь новое числовое значение в чат в течение 5 минут.",
                parse_mode="HTML"
            )

    elif data.startswith("tf_"):
        await query.answer()
        tf = data.split("_")[1]
        set_user_state(chat_id, tf=tf)
        await query.edit_message_text(f"✅ Таймфрейм: <b>{tf}</b>", parse_mode="HTML")

    elif data.startswith("news_"):
        await query.answer()
        ticker = data.split("_")[1]
        await query.edit_message_text(f"⏳ Загружаю новости для {ticker}...", parse_mode="HTML")
        sector = MOEX_STOCKS.get(ticker, ("", "", ""))[2]
        news = await fetch_russian_news(ticker, sector)
        lines = [f"📰 <b>События - {ticker}</b>\n"]
        for it in news[:5]:
            lines.append(f"⚪ {esc(news_display_text(it, 120))}\n")
        await query.edit_message_text("\n".join(lines), parse_mode="HTML")

    elif data.startswith("analyze_"):
        await query.answer()
        parts = data.split("_")
        ticker = parts[1]
        tf = parts[2] if len(parts) > 2 else DEFAULT_TF
        await query.edit_message_text(f"⏳ Перерасчет {ticker} [{tf}]...", parse_mode="HTML")
        mode_cfg = TRADE_MODES[get_user_state(chat_id)["mode"]]
        result = await analyze_stock(ticker, tf, mode_cfg)
        await query.edit_message_text(format_analysis(result), parse_mode="HTML")

    elif data.startswith("wl_add_"):
        ticker = data.split("_", 2)[2]
        ok, msg = add_to_watchlist(ticker)
        await query.answer(msg.replace("<b>", "").replace("</b>", "")[:200], show_alert=True)

    elif data.startswith("fut_"):
        await query.answer()
        parts = data.split("_")
        code = parts[1]
        tf_  = parts[2] if len(parts) > 2 else DEFAULT_TF
        await query.edit_message_text(
            f"⏳ Анализирую фьючерс {esc(code)} [{tf_}]...", parse_mode="HTML")
        mode_cfg = TRADE_MODES[get_user_state(chat_id)["mode"]]
        result = await analyze_futures(code, tf_, mode_cfg)
        await query.edit_message_text(format_analysis(result), parse_mode="HTML")

    elif data.startswith("enter2_") or data.startswith("enter2f_"):
        force = data.startswith("enter2f_")           # v51: «войти всё равно»
        key = data.split("_", 1)[1]
        td = _pending_trades.get(key)
        if not td:
            await query.answer("Данные устарели, запроси сигнал заново", show_alert=True)
            return
        ticker    = td["ticker"]
        direction = td["direction"]
        entry     = td["entry"]
        sl        = td["sl"]
        tp1       = td["tp1"]
        tp2       = td["tp2"]
        tp3       = td["tp3"]
        if not force:      # v51: защита от устаревшего сигнала и ухода цены (раньше жила только в неиспользуемой ветке enter_)
            _age = (time.time() - float(td.get("ts", time.time()))) / 60
            _age2 = _get_signal_age_minutes(ticker, direction)
            if _age2 is not None:
                _age = max(_age, _age2)
            _why = None
            if _age > SIGNAL_STALE_AFTER_MIN:
                _why = f"сигнал устарел: прошло {_age:.0f} мин (лимит {SIGNAL_STALE_AFTER_MIN} мин)"
            else:
                try:
                    _fg = (MOEX_STOCKS.get(ticker) or (None,))[0]
                    if _fg and ticker not in FUTURES_USD_PRICED and entry:
                        _rp = await fetch_last_price_tinkoff(_fg, urgent=True)
                        if _rp and abs(_rp / entry - 1) * 100 >= 1.0:
                            _why = f"цена ушла: в сигнале {fmt_price(entry)}, сейчас {fmt_price(_rp)} ({(_rp / entry - 1) * 100:+.1f}%)"
                except Exception:
                    pass
            if _why:
                await query.answer("⚠️ " + _why, show_alert=True)
                _kb = InlineKeyboardMarkup([[InlineKeyboardButton("🔄 Пересчитать", callback_data=f"recalc_{ticker}_{direction}"),
                                             InlineKeyboardButton("⚠️ Войти всё равно", callback_data=f"enter2f_{key}")]])
                try:
                    await query.message.reply_text(f"⚠️ <b>{esc(ticker)}</b>: {esc(_why)}", parse_mode="HTML", reply_markup=_kb)
                except Exception:
                    pass
                return
        tf = get_user_state(chat_id)["tf"]
        try:
            trade_id = await open_trade_safe(ticker, direction, entry, sl, tp1, tp2, tp3, chat_id, tf)
        except ValueError as e:
            await query.answer(f"❌ Ошибка: {e}", show_alert=True)
            return
        risk_pct = abs(entry - sl) / entry * 100 if entry else 0
        direction_e = "🟩 LONG" if direction == "LONG" else "🟥 SHORT"
        await query.answer("✅ Сделка открыта!", show_alert=True)
        await query.message.reply_text(
            f"✅ <b>Сделка открыта!</b>\n\n"
            f"<b>{esc(ticker)}</b> {direction_e}\n"
            f"Вход: {fmt_price(entry)}  |  Риск: {risk_pct:.1f}%\n"
            f"SL: {fmt_price(sl)}\nTP1: {fmt_price(tp1)} → SL в безубыток\n"
            f"TP2: {fmt_price(tp2)} → SL на TP1\nTP3: {fmt_price(tp3)} → Закрытие\n\n"
            f"Алерты придут автоматически.\n/trades - все позиции",
            parse_mode="HTML"
        )

    elif data.startswith("recalc_"):
        
        parts = data.split("_")
        try:
            ticker    = parts[1]
            direction = parts[2]
        except IndexError:
            await query.answer("Ошибка данных", show_alert=True)
            return

        await query.answer("🔄 Пересчитываю...")
        tf = get_user_state(chat_id)["tf"]
        mode_cfg = TRADE_MODES[get_user_state(chat_id)["mode"]]

        try:
            fresh = await analyze_stock(ticker, tf, mode_cfg)
        except Exception as e:
            logger.warning(f"recalc_ analyze_stock error for {ticker}: {e}")
            fresh = None

        if not fresh or "error" in fresh:
            await query.message.reply_text(
                f"❌ Не удалось пересчитать {ticker} - {fresh.get('error', 'нет данных') if fresh else 'нет данных'}.\n"
                f"Попробуй /analyze {ticker} вручную."
            )
            return

        fresh_sl_tp = fresh.get("sl_tp", {})
        fresh_signal = fresh.get("tech_signal", "")
        fresh_direction = "LONG" if "LONG" in fresh_signal else ("SHORT" if "SHORT" in fresh_signal else "")

        if not fresh_sl_tp or fresh_direction != direction:
            await query.message.reply_text(
                f"ℹ️ <b>{ticker}</b>: свежий анализ больше не даёт сигнал {direction}.\n"
                f"Текущий сигнал: {esc(fresh_signal)}\n\n"
                f"Открой /analyze {ticker} чтобы увидеть полную картину.",
                parse_mode="HTML"
            )
            return

        new_price = fresh.get("price", 0)
        new_sl  = fresh_sl_tp.get("sl", 0)
        new_tp1 = fresh_sl_tp.get("tp1", 0)
        new_tp2 = fresh_sl_tp.get("tp2", 0)
        new_tp3 = fresh_sl_tp.get("tp3", 0)
        new_risk = abs(new_price - new_sl) / new_price * 100 if new_price else 0
        new_rr   = abs(new_tp1 - new_price) / abs(new_price - new_sl) if new_price != new_sl else 0

        await query.message.reply_text(
            f"🔄 <b>Пересчитано от текущей цены - {ticker}</b>\n\n"
            f"Цена сейчас: <b>{fmt_price(new_price)} ₽</b>\n"
            f"Скор: {fresh.get('tech_score', 0)}/100\n\n"
            f"Новый SL: {fmt_price(new_sl)} ₽ (риск {new_risk:.1f}%)\n"
            f"TP1: {fmt_price(new_tp1)} ₽\n"
            f"TP2: {fmt_price(new_tp2)} ₽\n"
            f"TP3: {fmt_price(new_tp3)} ₽ (R/R {new_rr:.1f})\n\n"
            f"<i>Уровни найдены заново от реальной цены рынка, "
            f"не сдвинуты арифметически от старого сигнала.</i>",
            parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton(
                f"✅ Войти по {fmt_price(new_price)} ₽",
                callback_data=f"enterforce_{ticker}_{direction}_{fmt_price_cb(new_price)}_{fmt_price_cb(new_sl)}_{fmt_price_cb(new_tp1)}_{fmt_price_cb(new_tp2)}_{fmt_price_cb(new_tp3)}"
            )]])
        )

    elif data.startswith("enterforce_"):
        
        parts = data.split("_")
        try:
            ticker    = parts[1]
            direction = parts[2]
            entry     = float(parts[3])
            sl        = float(parts[4])
            tp1       = float(parts[5])
            tp2       = float(parts[6])
            tp3       = float(parts[7])
        except (IndexError, ValueError):
            await query.answer("Ошибка данных", show_alert=True)
            return

        tf = get_user_state(chat_id)["tf"]
        meta          = context.chat_data.get(f"last_analysis_{ticker}", {})
        tech_score    = meta.get("tech_score", 0)
        filter_status = meta.get("filter_status", "")
        anomaly       = meta.get("anomaly", "")
        ai_summary    = meta.get("ai_summary", "MANUAL (цена устарела, вход подтверждён вручную)")

        try:
            await open_trade_safe(
                ticker, direction, entry, sl, tp1, tp2, tp3, chat_id, tf,
                tech_score=tech_score, filter_status=filter_status,
                anomaly=anomaly, ai_summary=ai_summary,
            )
        except ValueError as e:
            await query.answer(f"❌ Ошибка: {e}", show_alert=True)
            return

        risk_pct    = abs(entry - sl) / entry * 100 if entry else 0
        direction_e = "🟩 LONG" if direction == "LONG" else "🟥 SHORT"

        await query.answer("✅ Сделка открыта по старой цене", show_alert=True)
        await query.edit_message_text(
            f"✅ <b>Сделка открыта (вход по цене сигнала)!</b>\n\n"
            f"<b>{esc(ticker)}</b> {direction_e}\n"
            f"Вход: {fmt_price(entry)} ₽  |  Риск: {risk_pct:.1f}%\n"
            f"SL: {fmt_price(sl)} ₽\n"
            f"TP1: {fmt_price(tp1)} ₽ → SL в безубыток\n"
            f"TP2: {fmt_price(tp2)} ₽ → SL на TP1\n"
            f"TP3: {fmt_price(tp3)} ₽ → Закрытие\n\n"
            f"<i>⚠️ Вход подтверждён по устаревшей цене вручную.</i>\n\n"
            f"Алерты придут автоматически.\n/trades - все позиции",
            parse_mode="HTML"
        )

    elif data.startswith("enter_"):
        parts = data.split("_")
        try:
            ticker    = parts[1]
            direction = parts[2]
            entry     = float(parts[3])  
            sl        = float(parts[4])
            tp1       = float(parts[5])
            tp2       = float(parts[6])
            tp3       = float(parts[7])
        except (IndexError, ValueError):
            await query.answer("Ошибка данных", show_alert=True)
            return

        signal_age_min = _get_signal_age_minutes(ticker, direction)
        if signal_age_min is not None and signal_age_min > SIGNAL_STALE_AFTER_MIN:
            await query.answer(
                f"⚠️ Сигналу {signal_age_min:.0f} мин - устарел!",
                show_alert=True
            )
            await query.message.reply_text(
                f"⏰ <b>Сигнал устарел - {ticker}</b>\n\n"
                f"Этому сигналу уже {signal_age_min:.0f} минут "
                f"(актуальны ~{SIGNAL_STALE_AFTER_MIN - 10} мин).\n"
                f"Технический сетап (VWAP/RSI/объём) мог полностью развалиться "
                f"за это время, даже если цена почти не изменилась.\n\n"
                f"<i>Открой заново /analyze {ticker} чтобы получить свежий сигнал, "
                f"или используй кнопку ниже чтобы войти по старому сигналу на свой риск.</i>",
                parse_mode="HTML",
                reply_markup=InlineKeyboardMarkup([[InlineKeyboardButton(
                    f"⚠️ Всё равно войти по {fmt_price(entry)} ₽",
                    callback_data=f"enterforce_{ticker}_{direction}_{fmt_price_cb(entry)}_{fmt_price_cb(sl)}_{fmt_price_cb(tp1)}_{fmt_price_cb(tp2)}_{fmt_price_cb(tp3)}"
                )]])
            )
            return

        figi_check = MOEX_STOCKS.get(ticker.upper(), ("",))[0] or FUTURES.get(ticker.upper(), ("",))[0]
        real_price = await fetch_last_price_tinkoff(figi_check) if figi_check else None

        price_drift_pct = 0.0
        price_warning   = ""
        if real_price and entry:
            price_drift_pct = (real_price - entry) / entry * 100
            drift_abs = abs(price_drift_pct)

            is_worse = ((direction == "LONG" and real_price > entry) or
                       (direction == "SHORT" and real_price < entry))

            if drift_abs >= 1.0:
                
                await query.answer(
                    f"⚠️ Цена ушла на {price_drift_pct:+.2f}% от сигнала!",
                    show_alert=True
                )
                risk_now = abs(real_price - sl) / real_price * 100 if real_price else 0
                rr_tp1_now = abs(tp1 - real_price) / abs(real_price - sl) if (real_price and real_price != sl) else 0
                if is_worse:
                    direction_note = "📉 Заходишь по значительно худшей цене чем сигнал."
                else:
                    direction_note = "📈 Цена ушла в твою пользу - риск ниже расчётного."

                await query.message.reply_text(
                    f"⚠️ <b>Цена сигнала устарела - {ticker}</b>\n\n"
                    f"Цена в сигнале: {fmt_price(entry)} ₽\n"
                    f"Цена сейчас: <b>{fmt_price(real_price)} ₽</b> ({price_drift_pct:+.2f}%)\n\n"
                    f"{direction_note}\n"
                    f"Новый риск до SL: {risk_now:.2f}%\n"
                    f"Новый R/R до TP1: 1:{rr_tp1_now:.1f}\n\n"
                    f"<i>Нажми «Пересчитать» чтобы получить свежие уровни от "
                    f"текущей цены (заново найдёт support/resistance, а не "
                    f"просто сдвинет старые), или войди по цене сигнала "
                    f"на свой риск.</i>",
                    parse_mode="HTML",
                    reply_markup=InlineKeyboardMarkup([
                        [InlineKeyboardButton(
                            "🔄 Пересчитать от текущей цены",
                            callback_data=f"recalc_{ticker}_{direction}"
                        )],
                        [InlineKeyboardButton(
                            f"⚠️ Всё равно войти по {fmt_price(entry)} ₽",
                            callback_data=f"enterforce_{ticker}_{direction}_{fmt_price_cb(entry)}_{fmt_price_cb(sl)}_{fmt_price_cb(tp1)}_{fmt_price_cb(tp2)}_{fmt_price_cb(tp3)}"
                        )],
                    ])
                )
                return
            elif drift_abs >= 0.3:
                price_warning = (f"\n⚠️ <i>Цена сдвинулась на {price_drift_pct:+.2f}% "
                                f"с момента сигнала (сейчас {fmt_price(real_price)} ₽)</i>")

        tf = get_user_state(chat_id)["tf"]
        meta          = context.chat_data.get(f"last_analysis_{ticker}", {})
        tech_score    = meta.get("tech_score", 0)
        filter_status = meta.get("filter_status", "")
        anomaly       = meta.get("anomaly", "")
        ai_summary    = meta.get("ai_summary", "MANUAL")

        try:
            trade_id = await open_trade_safe(
                ticker, direction, entry, sl, tp1, tp2, tp3, chat_id, tf,
                tech_score=tech_score, filter_status=filter_status,
                anomaly=anomaly, ai_summary=ai_summary,
            )
        except ValueError as e:
            await query.answer(f"❌ Ошибка: {e}", show_alert=True)
            return

        risk_pct    = abs(entry - sl) / entry * 100 if entry else 0
        direction_e = "🟩 LONG" if direction == "LONG" else "🟥 SHORT"

        await query.answer("✅ Сделка открыта!", show_alert=True)

        base_msg = (
            f"✅ <b>Сделка открыта!</b>\n\n"
            f"<b>{esc(ticker)}</b> {direction_e}\n"
            f"Вход: {fmt_price(entry)} ₽  |  Риск: {risk_pct:.1f}%\n"
            f"SL: {fmt_price(sl)} ₽\n"
            f"TP1: {fmt_price(tp1)} ₽ → SL в безубыток\n"
            f"TP2: {fmt_price(tp2)} ₽ → SL на TP1\n"
            f"TP3: {fmt_price(tp3)} ₽ → Закрытие"
            f"{price_warning}\n\n"
            f"⏳ <i>AI анализирует сделку...</i>"
        )
        sent = await query.message.reply_text(base_msg, parse_mode="HTML")

        try:
            sector = ""
            if ticker.upper() in MOEX_STOCKS:
                _, _, sector, *_ = MOEX_STOCKS[ticker.upper()]

            news_task      = fetch_russian_news(ticker, sector)
            commodity_task = fetch_commodity_news(sector)
            macro_task     = fetch_macro_news()
            news_res, commodity_res, macro_res = await asyncio.gather(
                news_task, commodity_task, macro_task, return_exceptions=True
            )

            news_items = []
            if not isinstance(news_res, Exception) and news_res:
                news_items += news_res
            if not isinstance(commodity_res, Exception) and commodity_res:
                news_items += commodity_res
            if not isinstance(macro_res, Exception) and macro_res:
                news_items += macro_res

            review = await ai_trade_review(
                ticker=ticker, direction=direction,
                entry=entry, sl=sl, tp1=tp1, tp2=tp2, tp3=tp3,
                tech_score=tech_score, filter_status=filter_status,
                news_items=news_items, meta=meta,
            )
        except Exception as e:
            logger.warning(f"ai_trade_review fetch error: {e}")
            review = ""

        ai_block = (
            f"\n\n🤖 <b>AI ревью:</b>\n{esc(review)}"
            if review else
            "\n\n<i>AI ревью недоступно.</i>"
        )
        await sent.edit_text(
            f"✅ <b>Сделка открыта!</b>\n\n"
            f"<b>{esc(ticker)}</b> {direction_e}\n"
            f"Вход: {fmt_price(entry)} ₽  |  Риск: {risk_pct:.1f}%\n"
            f"SL: {fmt_price(sl)} ₽\n"
            f"TP1: {fmt_price(tp1)} ₽ → SL в безубыток\n"
            f"TP2: {fmt_price(tp2)} ₽ → SL на TP1\n"
            f"TP3: {fmt_price(tp3)} ₽ → Закрытие"
            f"{price_warning}"
            f"{ai_block}\n\n"
            f"Алерты придут автоматически.\n/trades - все позиции",
            parse_mode="HTML"
        )

def _load_scanner_chats() -> list[int]:
    data = _load_json(RK_SCANNER_CHATS, None, [])
    return [int(x) for x in data if x]

def _save_scanner_chats(chats: list[int]) -> None:
    _save_json(RK_SCANNER_CHATS, None, chats)

SCANNER_CHAT_IDS: list[int] = _load_scanner_chats()

@admin_only
async def cmd_scan_start(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    if chat_id not in SCANNER_CHAT_IDS:
        SCANNER_CHAT_IDS.append(chat_id)
        _save_scanner_chats(SCANNER_CHAT_IDS)
        await update.message.reply_text(
            "✅ <b>Интрадей авто-сканер активирован.</b>\n\n"
            "Бот будет сканировать рынок каждые 30 минут во время торговых сессий:\n"
            "• Утренняя доп. сессия: 07:00 - 09:49 МСК (только ликвидные бумаги)\n"
            "• Дневная сессия: 10:00 - 18:40 МСК\n"
            "• Вечерняя сессия: 19:05 - 23:50 МСК\n\n"
            "<i>🔔 Перед закрытием сессии в 23:35 придет уведомление о закрытии сделок.</i>",
            parse_mode="HTML"
        )
    else:
        await update.message.reply_text("ℹ️ Авто-сканер уже запущен.")

@admin_only
async def cmd_scan_stop(update: Update, context: ContextTypes.DEFAULT_TYPE):
    chat_id = update.effective_chat.id
    if chat_id in SCANNER_CHAT_IDS:
        SCANNER_CHAT_IDS.remove(chat_id)
        _save_scanner_chats(SCANNER_CHAT_IDS)
        await update.message.reply_text("🔕 Авто-сканер отключен.")
    else:
        await update.message.reply_text("ℹ️ Авто-сканер не был запущен.")

_last_broadcast_signals: set = set()
_last_futures_signals: set = set()

_signal_generated_at: dict[str, float] = {}
SIGNAL_STALE_AFTER_MIN = 40  

def _register_signal_time(ticker: str, direction: str) -> None:
    _signal_generated_at[f"{ticker}_{direction}"] = time.time()

def _get_signal_age_minutes(ticker: str, direction: str) -> float | None:
    ts = _signal_generated_at.get(f"{ticker}_{direction}")
    if ts is None:
        return None
    return (time.time() - ts) / 60

_scanner_failure_state: dict = {
    "consecutive_failures": 0,
    "consecutive_data_failures": 0,  
    "last_failure_notify_ts": 0.0,
    "was_failing": False,  
}
SCANNER_FAILURE_NOTIFY_COOLDOWN = 3600  

async def _notify_scanner_issue(app, message: str):
    """Шлёт уведомление о проблеме сканера во все чаты, где включён авто-скан."""
    for chat_id in SCANNER_CHAT_IDS:
        try:
            await app.bot.send_message(chat_id, message, parse_mode="HTML")
        except Exception as e:
            logger.warning(f"_notify_scanner_issue: не удалось отправить в {chat_id}: {e}")

async def _evaluate_and_edit_signal(app, sent_msg, s: dict, chat_id: int, tf: str) -> None:
    ticker      = s["ticker"]
    sector      = s.get("sector", "")
    tech_signal = s.get("tech_signal", "")
    tech_score  = s.get("tech_score", 0)
    price       = s.get("price", 0)
    sl_tp       = s.get("sl_tp", {})

    try:
        # Собираем ВСЕ новости для ИИ
        news_items = s.get("news_items", [])
        if not news_items:
            n1, n2, n3, n4 = await asyncio.gather(
                fetch_russian_news(ticker, sector),
                fetch_commodity_news(sector),
                fetch_sector_news(sector),
                fetch_macro_news(),
                return_exceptions=True
            )
            news_items = []
            for res in (n1, n2, n3, n4):
                if not isinstance(res, Exception) and res:
                    news_items.extend(res)

        cal_info = check_calendar_block(ticker)
        div_info = check_dividend_cutoff(ticker)

        # effective_weight раньше был зашит (-4 / +5) и не совпадал с weight, поэтому
        # блок по отсечке/ЦБ никогда не доходил до ai_evaluate_news (порог blocking <= -8).
        _cal_w = -8 if cal_info.get("block") else -4
        div_blocks_long = bool(div_info.get("block")) and "LONG" in tech_signal
        _div_w = -9 if div_blocks_long else 5
        hard_block = bool(cal_info.get("block")) or div_blocks_long

        if cal_info.get("warning"):
            news_items.append({
                "title": f"ЭКОНОМИЧЕСКИЙ КАЛЕНДАРЬ: {cal_info['warning']}",
                "is_fact": True, "is_opinion": False, "event": "Календарь событий / ЦБ",
                "weight": _cal_w, "age_min": 5, "effective_weight": _cal_w, "source": "calendar", "relative": True
            })

        if div_info.get("dividend_info"):
            news_items.append({
                "title": f"ДИВИДЕНДЫ: {div_info['dividend_info']}",
                "is_fact": True, "is_opinion": False, "event": "Дивиденды",
                "weight": _div_w, "age_min": 5, "effective_weight": _div_w, "source": "dividends", "relative": True
            })

        # Прогоняем ИИ по всему контексту
        news_ai = await ai_evaluate_news(
            news_items, ticker, sector, tech_signal, tech_score,
            price_anomaly=s.get("price_anomaly"), htf_trend=s.get("htf_trend"),
            cal_check=cal_info, div_check=div_info,
        )

        filter_status = news_ai.get("filter_status", "CONFIRMED")
        event_type    = news_ai.get("event_type", "")

        # 🟢 DECISION LOG: структурированная запись "почему этот сигнал такой,
        # какой он есть" - каждый гейт со своим результатом, а не одна общая
        # строка filter_status. Хранится вместе с сигналом и переживает до
        # разбора исхода в /outcome_stats и /why.
        min_score_required = get_bot_settings()["min_tech_score_confirmed"]
        decision_log = [
            {"gate": "Технический score", "result": "PASS" if tech_score >= min_score_required else "WEAK",
             "detail": f"{tech_score} (порог {min_score_required})"},
            {"gate": "Календарь/ЦБ", "result": "BLOCK" if cal_info.get("block") else ("WARN" if cal_info.get("warning") else "PASS"),
             "detail": cal_info.get("warning") or "нет значимых событий"},
            {"gate": "Дивиденды/отсечка", "result": "BLOCK" if div_info.get("block") else ("WARN" if div_info.get("dividend_info") else "PASS"),
             "detail": div_info.get("dividend_info") or "нет отсечки рядом"},
            {"gate": "AI новостной фон", "result": filter_status,
             "detail": f"confidence={news_ai.get('confidence', 0)}%, weight={news_ai.get('event_weight', 0):+d}, horizon={news_ai.get('horizon', '?')} - {news_ai.get('summary', '')}".strip()},
        ]
        _save_last_decision(ticker, decision_log, filter_status)

        # Регистрируем результат в базе
        has_direction = "LONG" in tech_signal or "SHORT" in tech_signal
        if has_direction and sl_tp:
            signal_id = f"{ticker}_{tf}_{int(time.time())}"
            _pending_outcomes_add(signal_id, {
                "ticker": ticker, "tf": tf,
                "direction": "LONG" if "LONG" in tech_signal else "SHORT",
                "signal_ts": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                "entry_price": price, "sl": sl_tp.get("sl", 0), "tp1": sl_tp.get("tp1", 0),
                "tp2": sl_tp.get("tp2", 0), "tp3": sl_tp.get("tp3", 0),
                "tech_score": tech_score, "filter_status": filter_status,
                "event_type": event_type, "figi": MOEX_STOCKS.get(ticker, ("",))[0],
                "decision_log": decision_log, "ai_confidence": news_ai.get("confidence", 0),
                "mfe_pct": 0.0, "mae_pct": 0.0,
                # v53: признаки для офлайн-анализа (с катализатором / без, VWAP-растянутость, час, объём)
                "catalyst_score": (s.get("catalyst") or {}).get("score"),
                "has_catalyst": bool(((s.get("catalyst") or {}).get("score") or 0) >= float(get_bot_settings().get("min_catalyst_score", 35) or 0)),
                "rvol": (s.get("gates_summary") or {}).get("rvol"),
                "ext_vwap": (s.get("gates_summary") or {}).get("ext_vwap"),
                "ext_ema20": (s.get("gates_summary") or {}).get("ext_ema20"),
                "range_atr": (s.get("gates_summary") or {}).get("range_atr"),
                "atr_pct": s.get("atr_pct"), "hour_msk": msk_now().hour,
            })

        s["news_ai"] = news_ai
        s["final_signal"] = news_ai.get("confirmed", tech_signal)

        if cal_info.get("block"):
            s["final_signal"] = f"🚫 {tech_signal} - СТОП (Событие/ЦБ <30 мин)"
        elif div_blocks_long:
            s["final_signal"] = f"🚫 {tech_signal} - СТОП (дивидендная отсечка)"

        # 🟢 ВАЖНО: show_news=False скрывает списки новостей в автоскане!
        updated_text = format_analysis(s, show_news=False)

        kb = []
        direction = "LONG" if "LONG" in tech_signal else "SHORT"
        # Под жёстким СТОПом (ЦБ <30 мин / дивотсечка) кнопку входа не показываем
        if sl_tp and sl_tp.get("sl") and not hard_block:
            key = _gen_pending_key()
            _cleanup_pending_trades()
            _pending_trades[key] = {
                "ticker": ticker, "direction": direction,
                "entry": price, "sl": sl_tp.get("sl", 0),
                "tp1": sl_tp.get("tp1", 0), "tp2": sl_tp.get("tp2", 0), "tp3": sl_tp.get("tp3", 0),
                "ts": time.time()
            }
            kb.append([InlineKeyboardButton(f"✅ Войти {ticker} ({direction})", callback_data=f"enter2_{key}")])

        # Редактируем сообщение в чате
        await sent_msg.edit_text(
            updated_text, parse_mode="HTML",
            reply_markup=InlineKeyboardMarkup(kb) if kb else None
        )

        # 🤖 Автоторговля (по умолчанию ВЫКЛ): только подтверждённые сигналы v1, без жёстких СТОПов
        try:
            if (filter_status == "CONFIRMED" and not hard_block and sl_tp and "LONG" in tech_signal
                    and at_get_mode() != "off"):
                asyncio.create_task(autotrade_on_signal(app, s))
        except Exception as _at_e:
            logger.error(f"autotrade hook {ticker}: {_at_e}")

    except Exception as e:
        logger.error(f"_evaluate_and_edit_signal error for {ticker}: {e}", exc_info=True)


async def _refresh_signal_price(s: dict, direction: str) -> tuple[bool, str]:
    """Перед отправкой берём ТЕКУЩУЮ цену (в сигнале - закрытие свечи 0-15 мин назад).
    Цена убежала в сторону сделки больше price_drift_max_atr -> не догоняем (False).
    Цена ушла против сигнала сильно -> сетап сломан (False).
    Иначе вход/SL/TP пересчитываются от свежей цены. Меняет s in-place."""
    try:
        lim = float(get_bot_settings().get("price_drift_max_atr", 0.3) or 0)
        figi = MOEX_STOCKS.get(s["ticker"], ("",))[0]
        if not figi:
            return True, ""
        cur = await fetch_last_price_tinkoff(figi)
        if not cur or cur <= 0:
            return True, ""
        sig_price = float(s["price"])
        atr = float(s.get("atr_raw") or 0) or float(s.get("atr") or 0) or sig_price * 0.004
        sign = 1.0 if direction == "LONG" else -1.0
        drift = sign * (cur - sig_price) / atr   # >0: цена ушла в сторону сделки (догоняем)
        if lim > 0 and drift > lim:
            logger.info(f"{s['ticker']} {direction}: цена убежала на {drift:.2f} ATR "
                        f"({fmt_price(sig_price)} -> {fmt_price(cur)}), сигнал не отправлен")
            fn("cut_chase")
            return False, "chase"
        if lim > 0 and drift < -max(0.6, 2 * lim):
            logger.info(f"{s['ticker']} {direction}: цена ушла против сигнала на {-drift:.2f} ATR, сетап сломан")
            fn("cut_broken")
            return False, "broken"
        new_sl_tp = calculate_sl_tp_stocks(s["tech_signal"], cur, atr, s.get("supports"),
                                           s.get("resistances"), pd_levels=s.get("pd_levels"))
        if new_sl_tp:
            s["sl_tp"] = new_sl_tp
        s["price_signal"] = sig_price
        s["price"] = cur
        notes = []
        if s.get("pullback_entry"):
            notes.append(f"↩️ <b>Вход на откате</b> (импульс был у {fmt_price(s.get('pullback_from_price', 0))})")
        if abs(cur - sig_price) > 1e-12:
            notes.append(f"💲 Цена обновлена: {fmt_price(sig_price)} → {fmt_price(cur)} ({drift:+.2f} ATR)")
        if notes:
            s["candle_progress_note"] = "\n".join(notes) + ("\n" + s["candle_progress_note"] if s.get("candle_progress_note") else "")
        return True, ""
    except Exception as e:
        logger.debug(f"_refresh_signal_price {s.get('ticker')}: {e}")
        return True, ""


# >>> v53 quota >>>
_daily_sig_mem: dict = {}

def _daily_sig_key() -> str:
    return "moex:daily_sig:" + msk_now().strftime("%Y-%m-%d")

def _daily_sig_count() -> int:
    k = _daily_sig_key()
    r = _get_redis()
    if r:
        try:
            v = r.get(k)
            return int(v) if v else 0
        except Exception:
            pass
    return int(_daily_sig_mem.get(k, 0))

def _daily_sig_inc() -> None:
    k = _daily_sig_key()
    r = _get_redis()
    if r:
        try:
            r.incr(k)
            r.expire(k, 172800)
            return
        except Exception:
            pass
    _daily_sig_mem[k] = _daily_sig_mem.get(k, 0) + 1

def _sig_rank(s: dict) -> tuple:
    """Порядок отправки внутри скана: сначала с катализатором (score >= порога), затем по RVOL, затем по tech_score.
    Без подобранных весов: это только сортировка «лучшие первыми», порогов не вводит."""
    try:
        cs = float(((s.get("catalyst") or {}).get("score")) or 0)
    except Exception:
        cs = 0.0
    try:
        rv = float(((s.get("gates_summary") or {}).get("rvol")) or 0)
    except Exception:
        rv = 0.0
    try:
        ts = float(s.get("tech_score") or 0)
    except Exception:
        ts = 0.0
    try:
        thr = float(get_bot_settings().get("min_catalyst_score", 35) or 0)
    except Exception:
        thr = 35.0
    return (cs >= thr, rv, ts)
# <<< v53 quota <<<

async def run_scanner_broadcast(app):
    global _last_broadcast_signals
    tf = "15m"
    mode_cfg = TRADE_MODES[get_scan_mode()]
    wl = load_watchlist()
    if not wl:
        return
    long_sigs, short_sigs, watch_sigs, scan_stats = await _run_scan(wl, tf, mode_cfg, exclude_low_liquidity=True, record_stats=True)

    if scan_stats["failed_pct"] >= 50:
        _scanner_failure_state["consecutive_data_failures"] += 1
        return

    _scanner_failure_state["consecutive_data_failures"] = 0
    all_sigs = long_sigs + short_sigs
    if not all_sigs:
        return

    new_sigs = [s for s in all_sigs if f"{s['ticker']}_{s['tech_signal']}" not in _last_broadcast_signals]
    if not new_sigs:
        return

    _st53 = get_bot_settings()
    _cap53 = int(_st53.get("daily_signal_cap", 0) or 0)
    _per53 = min(int(_st53.get("signals_per_scan", 0) or 0) or 5, 5)
    new_sigs.sort(key=_sig_rank, reverse=True)
    sent_n = 0
    for s in new_sigs:
        if sent_n >= _per53:
            break
        if _cap53 and _daily_sig_count() >= _cap53:
            fn("quota_skip")
            break
        direction = "LONG" if "LONG" in s["tech_signal"] else "SHORT"
        # v35: свежая цена + отказ от входа в догонку (до регистрации в dedupe - чтобы не гасить повтор)
        _ok_fresh, _ = await _refresh_signal_price(s, direction)
        if not _ok_fresh:
            continue
        _last_broadcast_signals.add(f"{s['ticker']}_{s['tech_signal']}")

        # 🟢 Обратная сторона той же кросс-проверки: если по этому тикеру
        # и направлению уже недавно (<40 мин) прилетал новостной триггер
        # (run_news_driven_scan), не дублируем тем же самым техническим
        # сигналом - реестр общий (_signal_generated_at), обе стороны его
        # проверяют перед отправкой.
        if _get_signal_age_minutes(s["ticker"], direction) is not None:
            continue
        _register_signal_time(s["ticker"], direction)
        sent_n += 1
        _daily_sig_inc()
        fn("signal_sent")

        # 1. МГНОВЕННО формируем первичную карточку сигнала с плашкой ожидания ИИ
        s["news_ai"] = {
            "filter_status": "PENDING",
            "event_weight": 0,
            "summary": "⏳ AI анализ новостей, макрофона и ЦБ...",
        }
        initial_text = format_analysis(s, show_news=False)

        sl_tp = s.get("sl_tp", {})
        p  = s["price"]; sl = sl_tp.get("sl", 0)
        t1 = sl_tp.get("tp1", 0); t2 = sl_tp.get("tp2", 0); t3 = sl_tp.get("tp3", 0)
        key = _gen_pending_key()
        _cleanup_pending_trades()
        _pending_trades[key] = {
            "ticker": s["ticker"], "direction": direction,
            "entry": p, "sl": sl, "tp1": t1, "tp2": t2, "tp3": t3,
            "ts": time.time()
        }
        markup = InlineKeyboardMarkup([[InlineKeyboardButton(f"✅ Войти {fut_label(s['ticker'])} ({direction})", callback_data=f"enter2_{key}")]])

        # 2. Отправляем карточку сигнала
        for chat_id in SCANNER_CHAT_IDS:
            try:
                sent_msg = await app.bot.send_message(chat_id, initial_text, parse_mode="HTML", reply_markup=markup)
                
                # 3. Запускаем фоновый ИИ, который через 2 секунды ОТРЕДАКТИРУЕТ это же сообщение прямо в чате!
                asyncio.create_task(_evaluate_and_edit_signal(app, sent_msg, s, chat_id, tf))
            except Exception as e:
                logger.warning(f"Broadcast failed for {chat_id}: {e}")

_last_news_signals: set = set()

async def _analyze_post_news_action(
    ticker: str, figi: str, news_weight: int, news_title: str
) -> dict:
    """
    Смотрит что СДЕЛАЛА цена после выхода новости.
    Берёт последние 6 свечей 5m - это ~30 минут, окно отыгрывания.

    Возвращает:
        action:    "long" | "short" | "wait" | "ignore"
        reason:    строка с объяснением
        price:     текущая цена
        move_pct:  движение за последние 6 свечей %
        pumped:    True если памп уже был (>1.5%)
        dumped:    True если дамп уже был (>1.5%)
    """
    try:
        df = await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_5_MIN", 12)
        if df is None or len(df) < 4:
            return {"action": "wait", "reason": "нет данных свечей", "price": 0,
                    "move_pct": 0, "pumped": False, "dumped": False, "atr": 0}

        last   = df.iloc[-1]
        first  = df.iloc[-6] if len(df) >= 6 else df.iloc[0]
        price  = float(last["close"])
        open6  = float(first["open"])

        # 🟢 Грубый ATR-прокси (средний true range за доступные свечи) - нужен
        # для немедленного входа по сильной новости, когда цена ЕЩЁ не
        # подтвердила движение (см. needs_atr_sl_tp в run_news_driven_scan).
        # Не заменяет полноценный ATR(14) из calculate_indicators, но за 30
        # минут ожидания подтверждения по сильной новости можно упустить
        # часть движения - это компромисс между скоростью и точностью стопа.
        atr = float((df["high"] - df["low"]).mean())

        move_pct = (price - open6) / open6 * 100
        high6    = float(df.tail(6)["high"].max())
        low6     = float(df.tail(6)["low"].min())
        pumped   = (high6 - open6) / open6 * 100 > 1.5
        dumped   = (open6 - low6)  / open6 * 100 > 1.5

        avg_vol  = float(df["volume"].iloc[:-1].mean()) if len(df) > 1 else 1
        last_vol = float(last["volume"])
        vol_ratio = last_vol / avg_vol if avg_vol > 0 else 1.0

        if news_weight > 0:
            if pumped and price < high6 * 0.99 and vol_ratio < 0.7:
                
                return {"action": "short", "price": price, "move_pct": move_pct,
                        "pumped": pumped, "dumped": dumped, "atr": atr,
                        "reason": f"памп +{(high6-open6)/open6*100:.1f}% уже был, "
                                  f"цена откатила до {price:.2f}, объём ↓{vol_ratio:.1f}x - sell the news"}
            elif move_pct > 0.3 and vol_ratio >= 1.0:
                
                return {"action": "long", "price": price, "move_pct": move_pct,
                        "pumped": pumped, "dumped": dumped, "atr": atr,
                        "reason": f"рост +{move_pct:.1f}% с объёмом {vol_ratio:.1f}x - импульс продолжается"}
            elif abs(move_pct) < 0.3:
                
                return {"action": "wait", "price": price, "move_pct": move_pct,
                        "pumped": pumped, "dumped": dumped, "atr": atr,
                        "reason": f"цена не отреагировала ({move_pct:+.1f}%) - новость уже в цене или слабая"}
            else:
                return {"action": "long", "price": price, "move_pct": move_pct,
                        "pumped": pumped, "dumped": dumped, "atr": atr,
                        "reason": f"умеренный рост {move_pct:+.1f}%, подтверждение позитива"}

        else:
            if dumped and price > low6 * 1.01 and vol_ratio < 0.7:
                
                return {"action": "long", "price": price, "move_pct": move_pct,
                        "pumped": pumped, "dumped": dumped, "atr": atr,
                        "reason": f"дамп -{(open6-low6)/open6*100:.1f}% уже был, "
                                  f"отскок до {fmt_price(price)}, объём ↓ - возможен buy the dip"}
            elif move_pct < -0.3 and vol_ratio >= 1.0:
                return {"action": "short", "price": price, "move_pct": move_pct,
                        "pumped": pumped, "dumped": dumped, "atr": atr,
                        "reason": f"падение {move_pct:.1f}% с объёмом {vol_ratio:.1f}x - импульс вниз"}
            elif abs(move_pct) < 0.3:
                return {"action": "wait", "price": price, "move_pct": move_pct,
                        "pumped": pumped, "dumped": dumped, "atr": atr,
                        "reason": f"цена не отреагировала ({move_pct:+.1f}%) - новость нейтральна для рынка"}
            else:
                return {"action": "short", "price": price, "move_pct": move_pct,
                        "pumped": pumped, "dumped": dumped, "atr": atr,
                        "reason": f"умеренное падение {move_pct:+.1f}%, подтверждение негатива"}

    except Exception as e:
        logger.debug(f"post_news_action {ticker}: {e}")
        return {"action": "wait", "reason": f"ошибка анализа: {e}",
                "price": 0, "move_pct": 0, "pumped": False, "dumped": False}

RK_NEWS_TRIG = "moex:news:trigger_seen"
NEWS_TRIG_FILE = Path("news_trigger_seen.json")
NEWS_TRIG_SENT_H = float(os.getenv("NEWS_TRIGGER_TTL_H", "12"))                 # после отправки: не повторять обычную новость, часов
NEWS_TRIG_SENT_SUSTAINED_H = float(os.getenv("NEWS_TRIGGER_TTL_SUSTAINED_H", "36"))   # то же для «длящегося факта»
NEWS_TRIG_RECHECK_H = 0.5                                                      # не отправили (ждать/игнор): перепроверить через 30 мин, пока новость свежая
NEWS_TRIG_RECHECK_SUSTAINED_H = 3.0                                            # длящийся факт: перепроверять редко (каждая проверка = запрос к ИИ)
_news_trig_until: dict = {}
_news_trig_loaded = False

def _news_trig_load() -> None:
    global _news_trig_until, _news_trig_loaded
    if _news_trig_loaded:
        return
    _news_trig_loaded = True
    try:
        d = _load_json(RK_NEWS_TRIG, NEWS_TRIG_FILE, {})
        if isinstance(d, dict):
            _news_trig_until = {k: float(v) for k, v in d.items()}
    except Exception:
        _news_trig_until = {}

def _news_trig_blocked(key: str) -> bool:
    _news_trig_load()
    return time.time() < _news_trig_until.get(key, 0.0)

def _news_trig_block(key: str, hours: float) -> None:
    _news_trig_load()
    now = time.time()
    _news_trig_until[key] = now + hours * 3600
    for k in [k for k, v in _news_trig_until.items() if v < now - 3600]:
        _news_trig_until.pop(k, None)
    try:
        _save_json(RK_NEWS_TRIG, NEWS_TRIG_FILE, _news_trig_until)
    except Exception:
        pass

async def run_news_driven_scan(app):
    """
    Новостной сканер - смотрит на РЕАКЦИЮ ЦЕНЫ после новости.

    Логика:
    1. Нашли свежую сильную новость по тикеру из watchlist - либо в RSS
       за последние NEWS_MAX_AGE_MINUTES, либо ещё активный "длящийся факт"
       (дивиденды/байбек/допэмиссия, см. EVENT_DURATION_DAYS) - раньше сюда
       попадали только новости младше 30 минут, и допэмиссия/дивиденды за
       вчера уже никогда бы не всплыли здесь.
    2. Смотрим что сделала цена за последние 6 свечей 5m (~30 мин)
    3. AI + price action решают: лонг, шорт или ждать
    4. Если цена ещё НЕ подтвердила движение - шлём просто оповещение без
       кнопки "войти" (кнопка появляется только если action уже long/short
       и есть реальный тех. SL/TP) - именно то самое "NEWS_ONLY" поведение,
       которое раньше не работало в основном сканере вообще.
    """
    global _last_news_signals
    if not get_session_phase().get("trade", True):
        return                      # v50: во время клиринга/аукционов цена не двигается - «реакцию» мерить нечем
    wl = load_watchlist()
    if not wl:
        return

    async def _fetch_one(ticker: str):
        try:
            sector = MOEX_STOCKS.get(ticker, ("", "", ""))[2]
            news_items = await fetch_russian_news(ticker, sector)
            try:
                news_items = news_items + _load_ticker_facts(ticker)
            except Exception:
                pass
            return ticker, news_items
        except Exception as e:
            logger.debug(f"news scan {ticker}: {e}")
            return ticker, []

    try:
        
        results = await asyncio.wait_for(
            asyncio.gather(*[_fetch_one(t) for t in wl], return_exceptions=True),
            timeout=60.0
        )
    except asyncio.TimeoutError:
        logger.warning("run_news_driven_scan: таймаут загрузки новостей (60с), пропускаю цикл")
        return

    triggered = []
    for res in results:
        if isinstance(res, Exception):
            continue
        ticker, news_items = res
        if not news_items:
            continue

        strong_fresh = [
            it for it in news_items
            if it.get("is_fact") and not it.get("is_opinion")
            and it.get("is_specific")
            and not it.get("unconfirmed") and it.get("certainty", "fact") == "fact"
            and (it.get("source") == "sustained_fact" or it.get("age_min", 999) <= NEWS_MAX_AGE_MINUTES)
            and abs(it.get("weight", 0)) >= 6
        ]
        if not strong_fresh:
            continue

        best_news = max(strong_fresh, key=lambda x: abs(x.get("weight", 0)))
        # 🟢 Раньше ключ дедупа строился из title, а _load_ticker_facts вшивает
        # в title динамический префикс "[длится N.Nд]", который меняется
        # каждый цикл скана - ключ каждый раз новый, и один и тот же
        # длящийся факт (дивиденды/допэмиссия) спамился повторно. Для
        # sustained_fact используем стабильный event, для обычных RSS-новостей
        # оставляем title (он не меняется между циклами).
        sustained = best_news.get("source") == "sustained_fact"
        _t = re.sub(r"^\s*\[длится[^\]]*\]\s*", "", best_news["title"])[:60]       # убираем меняющийся префикс «[длится N.Nд]»
        sig_key   = f"news_{ticker}_{_t}"
        if _news_trig_blocked(sig_key):
            continue

        triggered.append({"ticker": ticker, "news": best_news, "sig_key": sig_key, "sustained": sustained})

    if not triggered:
        return

    for t in triggered:
        _news_trig_block(t["sig_key"], NEWS_TRIG_RECHECK_SUSTAINED_H if t["sustained"] else NEWS_TRIG_RECHECK_H)

    triggered = triggered[:5]

    # 🟢 Раньше цена/действие по каждому тикеру считались ПОСЛЕДОВАТЕЛЬНО
    # (await в for-цикле) - при нескольких одновременных триггерах сообщение
    # не отправлялось, пока не досчитается последний тикер. Теперь считаем
    # все параллельно - общее время = время одного самого медленного
    # запроса, а не сумма всех.
    pa_results = await asyncio.gather(
        *[_analyze_post_news_action(t["ticker"], MOEX_STOCKS.get(t["ticker"], ("", "", ""))[0],
                                     t["news"].get("weight", 0), t["news"]["title"])
          for t in triggered],
        return_exceptions=True,
    )

    ts_scan = msk_now().strftime("%H:%M")
    lines = [
        f"📰 <b>НОВОСТНОЙ ТРИГГЕР | {ts_scan} МСК</b>",
        "<i>Анализ реакции цены после новости</i>",
        "",
    ]
    kb = []
    needs_sl_tp: list[tuple[str, str, float]] = []  # (ticker, direction, price)

    for t, pa in zip(triggered, pa_results):
        if isinstance(pa, Exception) or not pa:
            continue
        ticker  = t["ticker"]
        news    = t["news"]
        weight  = news.get("weight", 0)
        name    = MOEX_STOCKS.get(ticker, ("", ticker, ""))[1]
        age     = news.get("age_min", 0)
        figi    = MOEX_STOCKS.get(ticker, ("", "", ""))[0]

        action    = pa["action"]
        price     = pa["price"]
        move_pct  = pa["move_pct"]
        reason    = pa["reason"]

        if price == 0:
            logger.warning(f"news_trigger: {ticker} (figi: {figi}) - Tinkoff API не вернул свечи (price=0). Пропускаем.")
            continue

        # v50: «цена не отреагировала, новость уже в цене» - это не сигнал; раньше такие сообщения шли каждые 2-5 минут.
        # Шлём только long/short или «ждать» по очень сильной новости (|вес|>=8) с ранним входом по ATR.
        _early = (action == "wait" and abs(weight) >= 8 and pa.get("atr", 0) > 0)
        if action not in ("long", "short") and not _early:
            logger.debug(f"news_trigger {ticker}: {action} - не отправляем ({reason})")
            continue
        _news_trig_block(t["sig_key"], NEWS_TRIG_SENT_SUSTAINED_H if t["sustained"] else NEWS_TRIG_SENT_H)

        action_emoji = {
            "long":   "🟢 ЛОНГ",
            "short":  "🔴 ШОРТ",
            "wait":   "⏳ ЖДАТЬ",
            "ignore": "⚪ ИГНОР",
        }.get(action, "⚪")

        news_emoji = "📈" if weight > 0 else "📉"

        lines += [
            f"{news_emoji} <b>{esc(ticker)}</b> - {esc(name)}",
            f"   <i>{esc(news_display_text(news, 110))}</i>",
            f"   Новость: {weight:+d}/10 | {age:.0f} мин назад",
            f"   Цена: {fmt_price(price)} ₽  {move_pct:+.1f}% за 30м",
            f"   {action_emoji} - {esc(reason)}",
            "",
        ]

        if action in ("long", "short") and price > 0:
            # 🟢 Кросс-проверка с техническим сканером: если по этому тикеру
            # и направлению уже недавно (<40 мин) был сигнал от run_scanner_
            # broadcast, не дублируем тем же самым по новостному триггеру -
            # раньше у новостного и технического сканера были полностью
            # раздельные dedup-наборы, и один и тот же вход мог прийти
            # двумя отдельными сообщениями почти одновременно.
            if _get_signal_age_minutes(ticker, action.upper()) is None:
                needs_sl_tp.append((ticker, action.upper(), price))
                _register_signal_time(ticker, action.upper())
            else:
                lines.append(f"   <i>Уже был сигнал по этому направлению недавно - не дублируем кнопку</i>")
                lines.append("")
        elif action == "wait" and abs(weight) >= 8 and price > 0 and pa.get("atr", 0) > 0:
            # 🟢 Раньше на "ждать" кнопки не было вообще - ждали до 30 минут
            # подтверждения ценой, и если новость реально сильная, часть
            # движения к этому моменту уже съедена. Для действительно
            # сильных новостей (|вес|>=8) даём немедленный вход по грубому
            # ATR вместо support/resistance (их ещё нет без движения цены) -
            # стопы шире обычного, риск явно помечен в тексте кнопки и
            # сообщения. Для слабых/средних новостей (<8) кнопки по-прежнему
            # нет - ждём подтверждения, как и раньше.
            atr = pa["atr"]
            direction = "LONG" if weight > 0 else "SHORT"

            if _get_signal_age_minutes(ticker, direction) is not None:
                lines.append(f"   <i>Уже был сигнал по этому направлению недавно - не дублируем кнопку</i>")
                lines.append("")
                continue
            _register_signal_time(ticker, direction)

            if direction == "LONG":
                sl, tp1, tp2, tp3 = price - atr * 1.5, price + atr * 2, price + atr * 3, price + atr * 4
            else:
                sl, tp1, tp2, tp3 = price + atr * 1.5, price - atr * 2, price - atr * 3, price - atr * 4

            key = _gen_pending_key()
            _cleanup_pending_trades()
            _pending_trades[key] = {"ticker": ticker, "direction": direction,
                                     "entry": price, "sl": sl, "tp1": tp1, "tp2": tp2, "tp3": tp3,
                                     "ts": time.time()}
            _sh_offer_pending("news", key)
            action_emoji = "🟢 ЛОНГ" if direction == "LONG" else "🔴 ШОРТ"
            kb.append([InlineKeyboardButton(
                f"⚠️ {action_emoji} {ticker} РАНО (ATR, без подтверждения)",
                callback_data=f"enter2_{key}"
            )])
            lines.append(f"   ⚠️ <i>Ранний вход по ATR доступен - стопы шире обычного, цена ЕЩЁ не подтвердила движение</i>")
            lines.append("")

    if needs_sl_tp:
        quick_results = await asyncio.gather(
            *[analyze_stock(tk, "5m", TRADE_MODES["mid"]) for tk, _, _ in needs_sl_tp],
            return_exceptions=True,
        )
        for (ticker, direction, price), quick in zip(needs_sl_tp, quick_results):
            try:
                if isinstance(quick, Exception) or not quick or "error" in quick or not quick.get("sl_tp"):
                    continue
                sl_tp = quick["sl_tp"]
                sl = sl_tp.get("sl", 0); t1 = sl_tp.get("tp1", 0)
                t2 = sl_tp.get("tp2", 0); t3 = sl_tp.get("tp3", 0)
                if sl and t1:
                    key = _gen_pending_key()
                    _cleanup_pending_trades()
                    _pending_trades[key] = {"ticker": ticker, "direction": direction,
                                                        "entry": price, "sl": sl, "tp1": t1, "tp2": t2, "tp3": t3,
                                                        "ts": time.time()}
                    _sh_offer_pending("news", key)
                    action_emoji = "🟢 ЛОНГ" if direction == "LONG" else "🔴 ШОРТ"
                    kb.append([InlineKeyboardButton(
                        f"✅ {action_emoji} {ticker} по новости",
                        callback_data=f"enter2_{key}"
                    )])
            except Exception as e:
                logger.debug(f"quick sl_tp for news {ticker}: {e}")

    if len(lines) <= 3:
        return                      # v50: нечего отправлять (все кандидаты отфильтрованы как «уже в цене»)
    text   = "\n".join(lines)
    markup = InlineKeyboardMarkup(kb) if kb else None

    for chat_id in SCANNER_CHAT_IDS:
        try:
            await app.bot.send_message(chat_id, text, parse_mode="HTML", reply_markup=markup)
        except Exception as e:
            logger.warning(f"News-driven broadcast failed for {chat_id}: {e}")

async def run_futures_broadcast(app):
    """Сканирует фьючерсы через analyze_futures и рассылает сигналы."""
    global _last_futures_signals
    if not get_futures_scan_enabled():
        return
    tf       = "15m"
    mode_cfg = TRADE_MODES[get_scan_mode()]
    fwl      = load_futures_watchlist()
    if not fwl:
        return

    results = []
    for code in fwl:
        try:
            r = await analyze_futures(code, tf, mode_cfg)
            if r and "error" not in r:
                results.append(r)
        except Exception as e:
            logger.debug(f"futures scan {code}: {e}")

    long_sigs  = [r for r in results if r["tech_signal"] == "🟩 LONG"]
    short_sigs = [r for r in results if r["tech_signal"] == "🟥 SHORT/ВЫХОД"]
    all_sigs   = sorted(long_sigs + short_sigs, key=lambda x: -x["tech_score"])

    if not all_sigs:
        return

    best_sigs, also_sigs = filter_correlated_futures(all_sigs)

    new_sigs = [s for s in best_sigs
                if f"fut_{s['ticker']}_{s['tech_signal']}" not in _last_futures_signals]
    if not new_sigs:
        return

    for s in new_sigs:
        _last_futures_signals.add(f"fut_{s['ticker']}_{s['tech_signal']}")
        direction = "LONG" if "LONG" in s["tech_signal"] else "SHORT"
        _register_signal_time(s["ticker"], direction)

    new_also = [s for s in also_sigs
                if f"fut_{s['ticker']}_{s['tech_signal']}" not in _last_futures_signals]

    ts_scan = msk_now().strftime("%H:%M")
    lines = [
        f"📊 <b>СИГНАЛЫ ПО ФЬЮЧЕРСАМ [{tf}] | {ts_scan} МСК</b>",
        "<i>Срочный рынок FORTS</i>", "",
    ]
    for s in new_sigs[:4]:
        sig_e  = "🟩 LONG" if "LONG" in s["tech_signal"] else "🟥 SHORT"
        sl_tp  = s.get("sl_tp", {})
        sl     = sl_tp.get("sl", 0)
        tp1    = sl_tp.get("tp1", 0)
        tp2    = sl_tp.get("tp2", 0)
        rr     = sl_tp.get("rr_ratio", 0)
        reason = s["tech_reasons"][0] if s["tech_reasons"] else "-"
        lines += [
            f"<b>{esc(fut_label(s['ticker']))}</b> - {esc(s['name'])}",
            f" 💰 {fmt_price(s['price'])} | Скор: {s['tech_score']}/100 | {sig_e}",
            f" ⚙️ {esc(reason)}",
        ]
        if sl and tp1:
            risk = abs(s["price"] - sl) / s["price"] * 100 if s["price"] else 0
            lines.append(
                f" SL: {fmt_price(sl)} ({risk:.1f}%) | TP1: {fmt_price(tp1)} | TP2: {fmt_price(tp2)} | R/R {rr:.1f}"
            )
        lines.append("")

    if new_also:
        also_tickers = ", ".join(s["ticker"] for s in new_also[:5])
        lines.append(f"<i>📎 Коррелирует: {also_tickers} - аналогичный сигнал</i>")
        lines.append("")

    text = "\n".join(lines)
    kb   = []
    for s in new_sigs[:4]:
        sl_tp = s.get("sl_tp", {})
        if sl_tp and sl_tp.get("sl"):
            direction = "LONG" if "LONG" in s["tech_signal"] else "SHORT"
            p  = s["price"]; sl = sl_tp.get("sl", 0)
            t1 = sl_tp.get("tp1", 0); t2 = sl_tp.get("tp2", 0); t3 = sl_tp.get("tp3", 0)
            
            key = _gen_pending_key()
            _cleanup_pending_trades()
            _pending_trades[key] = {"ticker": s["ticker"], "direction": direction,
                                    "entry": p, "sl": sl, "tp1": t1, "tp2": t2, "tp3": t3,
                                    "ts": time.time()}
            _sh_offer_pending("futures", key)
            cb = f"enter2_{key}"
            kb.append([InlineKeyboardButton(f"✅ Войти {fut_label(s['ticker'])} ({direction})", callback_data=cb)])
    markup = InlineKeyboardMarkup(kb) if kb else None

    for chat_id in SCANNER_CHAT_IDS:
        try:
            await app.bot.send_message(chat_id, text, parse_mode="HTML", reply_markup=markup)
        except Exception as e:
            logger.warning(f"Futures broadcast {chat_id}: {e}")

OUTCOME_WINDOW_MIN = 240

def _outcome_window_end(signal_dt: datetime) -> datetime:
    """v51: окно исхода - не больше OUTCOME_WINDOW_MIN и не дальше конца сессии сигнала (основная до 18:50, вечерняя до 23:50): без ночных гэпов и клиринга."""
    t = signal_dt.astimezone(timezone(timedelta(hours=3)))
    hm = (t.hour, t.minute)
    if hm < (18, 50):
        end = t.replace(hour=18, minute=50, second=0, microsecond=0)
    elif hm >= (19, 0):
        end = t.replace(hour=23, minute=50, second=0, microsecond=0)
    else:
        end = t + timedelta(minutes=10)
    return min(signal_dt + timedelta(minutes=OUTCOME_WINDOW_MIN), max(end.astimezone(timezone.utc), signal_dt + timedelta(minutes=5)))

def _resolve_outcome_from_candles(data: dict, df, now_utc: datetime) -> dict:
    """Исход сигнала по HIGH/LOW 5m-свечей за окно 240 минут после сигнала.
    Раньше трекер раз в 15 минут смотрел ПОСЛЕДНЮЮ цену: касания SL/TP внутри свечи терялись
    (отсюда 79% «протухли» и заниженные TP/SL/MFE/MAE). Теперь:
    - если в одной свече задеты и SL, и TP - считаем SL первым (консервативно);
    - P&L при TP/SL считается по уровню, а не по случайной цене в момент опроса;
    - окно жёстко 240 мин от сигнала (ночь/выходные не «растягивают» исход на утреннюю цену).
    Возвращает {"outcome": ..., "pnl_pct", "mfe_pct", "mae_pct", "elapsed_min"} или {"pending": True, ...}."""
    signal_dt = datetime.fromisoformat(data["signal_ts"])
    if signal_dt.tzinfo is None:
        signal_dt = signal_dt.replace(tzinfo=timezone.utc)
    window_end = _outcome_window_end(signal_dt)
    is_long = data["direction"] == "LONG"
    entry = float(data["entry_price"])
    sl  = float(data.get("sl") or 0)
    tp1 = float(data.get("tp1") or 0)
    tp2 = float(data.get("tp2") or 0)
    tp3 = float(data.get("tp3") or 0)

    def pct(p: float) -> float:
        return (p - entry) / entry * 100 if is_long else (entry - p) / entry * 100

    mfe = mae = 0.0
    last_close = None
    outcome = level = hit_ts = None
    sig_ts = pd.Timestamp(signal_dt)
    end_ts = pd.Timestamp(window_end)

    if df is not None and len(df):
        for _, c in df.iterrows():
            ts = pd.Timestamp(c["timestamp"])
            if ts.tzinfo is None:
                ts = ts.tz_localize("UTC")
            if ts < sig_ts or ts >= end_ts:
                continue
            hi, lo, cl = float(c["high"]), float(c["low"]), float(c["close"])
            fav, adv = (hi, lo) if is_long else (lo, hi)
            mfe = max(mfe, pct(fav))
            mae = min(mae, pct(adv))
            last_close = cl
            if is_long:
                sl_t = bool(sl) and lo <= sl
                t3 = bool(tp3) and hi >= tp3
                t2 = bool(tp2) and hi >= tp2
                t1 = bool(tp1) and hi >= tp1
            else:
                sl_t = bool(sl) and hi >= sl
                t3 = bool(tp3) and lo <= tp3
                t2 = bool(tp2) and lo <= tp2
                t1 = bool(tp1) and lo <= tp1
            if sl_t:   outcome, level = "sl_hit", sl
            elif t3:   outcome, level = "tp3_hit", tp3
            elif t2:   outcome, level = "tp2_hit", tp2
            elif t1:   outcome, level = "tp1_hit", tp1
            if outcome:
                hit_ts = ts
                break

    if outcome:
        return {"outcome": outcome, "pnl_pct": round(pct(level), 2),
                "mfe_pct": round(mfe, 2), "mae_pct": round(mae, 2),
                "elapsed_min": round(max(0.0, (hit_ts - sig_ts).total_seconds() / 60), 0)}
    if now_utc >= window_end + timedelta(minutes=5):
        return {"outcome": "expired_no_move",
                "pnl_pct": round(pct(last_close), 2) if last_close else 0.0,
                "mfe_pct": round(mfe, 2), "mae_pct": round(mae, 2),
                "elapsed_min": float(OUTCOME_WINDOW_MIN)}
    return {"pending": True, "mfe_pct": round(mfe, 2), "mae_pct": round(mae, 2)}


async def retro_check_signals_loop():
    """
    Раз в 5 минут проверяет pending-сигналы (_pending_outcomes_add): исход считается по
    high/low 5m-свечей за окно 240 минут (см. _resolve_outcome_from_candles).
    Результат пишется в RK_OUTCOME_STATS для /outcome_stats. Записи нового трекера помечены
    tracker="hl" - их нельзя напрямую сравнивать со старыми (те мерились по last price).
    """
    while True:
        try:
            pending = _pending_outcomes_get_all()
            now_utc = datetime.now(timezone.utc)

            for signal_id, data in pending.items():
                try:
                    figi  = data.get("figi", "")
                    entry = data.get("entry_price")
                    if not figi or not entry or entry <= 0:
                        _pending_outcomes_remove(signal_id)
                        continue

                    signal_dt = datetime.fromisoformat(data["signal_ts"])
                    if signal_dt.tzinfo is None:
                        signal_dt = signal_dt.replace(tzinfo=timezone.utc)
                    window_end = _outcome_window_end(signal_dt)
                    to_dt = min(now_utc, window_end + timedelta(minutes=5))

                    df = await fetch_candles_tinkoff(
                        figi, "CANDLE_INTERVAL_5_MIN", 120,
                        dt_from_arg=(signal_dt - timedelta(minutes=5)).replace(tzinfo=None),
                        dt_to_arg=to_dt.replace(tzinfo=None),
                    )
                    if df is None:
                        # свечей нет (сбой API / выходные) - не копим pending вечно
                        if (now_utc - signal_dt).total_seconds() > 26 * 3600:
                            logger.info(f"outcome {signal_id}: нет свечей >26ч, удаляю из pending")
                            _pending_outcomes_remove(signal_id)
                        continue

                    res = _resolve_outcome_from_candles(data, df, now_utc)
                    if res.get("pending"):
                        data["mfe_pct"] = res["mfe_pct"]
                        data["mae_pct"] = res["mae_pct"]
                        _pending_outcomes_add(signal_id, data)
                        continue

                    outcome = res["outcome"]
                    pnl_pct = res["pnl_pct"]
                    is_ai_hit = "tp" in outcome or pnl_pct > 0.3
                    ev_type_logged = data.get("event_type", "")
                    if ev_type_logged:
                        update_ai_memory_stat(ev_type_logged, is_ai_hit)
                    _outcome_stats_append({
                        "ticker":        data["ticker"],
                        "tf":            data["tf"],
                        "direction":     data["direction"],
                        "outcome":       outcome,
                        "pnl_pct":       pnl_pct,
                        "mfe_pct":       res["mfe_pct"],
                        "mae_pct":       res["mae_pct"],
                        "tech_score":    data.get("tech_score", 0),
                        "filter_status": data.get("filter_status", ""),
                        "ai_confidence": data.get("ai_confidence", 0),
                        "event_type":    ev_type_logged,
                        "decision_log":  data.get("decision_log", []),
                        "signal_ts":     data["signal_ts"],
                        "resolved_ts":   datetime.now(timezone.utc).isoformat(timespec="seconds"),
                        "elapsed_min":   res["elapsed_min"],
                        "engine":        data.get("engine", "v1"),
                        "tracker":       "hl",
                        **{k: data.get(k) for k in ("entry_price", "sl", "tp1", "tp2", "tp3", "catalyst_score", "has_catalyst", "rvol",
                                              "ext_vwap", "ext_ema20", "range_atr", "atr_pct", "hour_msk") if data.get(k) is not None},
                    })
                    _pending_outcomes_remove(signal_id)

                except Exception as item_err:
                    logger.debug(f"retro_check item {signal_id}: {item_err}")

        except Exception as e:
            logger.warning(f"retro_check_signals_loop error: {e}")

        await asyncio.sleep(300)

# 🟢 v35: сетка 5 минут + 20 сек после границы. Раньше: скан каждые 10 минут от :00 (цена в сигнале
# - закрытие свечи до 15 минут назад) + сам скан 3-5 минут. Теперь акции и v2 сканируются сразу
# ПОСЛЕ закрытия 15m-свечи (:00/:15/:30/:45 + 20с), а фьючерсы/памп-дамп/новости - как раньше,
# каждые 10 минут (новости для ликвидных живут 10 мин - реже сканировать нельзя).
SCAN_GRID_MIN = 5
SCAN_OFFSET_SEC = 20
_scanner_state: dict = {"first": True, "reset_key": None}

def _seconds_to_next_scan(now: datetime | None = None) -> float:
    now = now or msk_now()
    base = now.replace(minute=(now.minute // SCAN_GRID_MIN) * SCAN_GRID_MIN, second=0, microsecond=0)
    nxt = base + timedelta(seconds=SCAN_OFFSET_SEC)
    if nxt <= now + timedelta(seconds=2):
        nxt = base + timedelta(minutes=SCAN_GRID_MIN, seconds=SCAN_OFFSET_SEC)
    # напоминание «до закрытия 15 минут» (на сетке 23:34-23:36 раньше не попадал ни один тик)
    warn = now.replace(hour=23, minute=35, second=5, microsecond=0)
    if now < warn < nxt:
        nxt = warn
    return max(2.0, (nxt - now).total_seconds())

def _maybe_reset_session_state(hour: int) -> None:
    """Сброс дедупа v2 и вотчей отката на тех же границах, где v1 сбрасывает свой дедуп.
    Баг v2: _last_shadow_v2_signals не сбрасывался -> пара тикер+направление стреляла один раз
    до перезапуска бота."""
    bucket = 0 if hour < 7 else (1 if hour < 9 else (2 if hour < 19 else 3))
    key = (msk_now().date(), bucket)
    if _scanner_state.get("reset_key") != key:
        _scanner_state["reset_key"] = key
        _last_shadow_v2_signals.clear()
        _pullback_watch.clear()

async def scanner_loop(app):
    """Главный фоновый цикл сканера рынка."""
    global _last_broadcast_signals
    global _last_futures_signals
    global _last_news_signals
    while True:
        try:
            _update_heartbeat("scanner_loop")
            day, hour, minute = get_msk_time()
            _maybe_reset_session_state(hour)
            is_trading_day     = is_trading_day_moex()
            is_morning_session = (7 <= hour < 9)
            is_main_session    = (9 <= hour < 18) or (hour == 18 and minute < 40)
            is_evening_session = (19 <= hour < 23) or (hour == 23 and minute < 50)
            is_trading_time    = is_trading_day and (
                is_morning_session or is_main_session or is_evening_session
            )

            if is_trading_day and hour == 7 and minute < 2:
                _last_broadcast_signals = set()
                _last_futures_signals   = set()
                _last_news_signals      = set()
                _pd_sent.clear()
                # 🟢 _cache/_news_cache - обычные dict без лимита размера и
                # без TTL-очистки (в отличие от _AI_CACHE, у которого лимит
                # 500 записей). При активном использовании /analyze с разными
                # тикерами/интервалами они могут расти без ограничения. Чистим
                # раз в день на утреннем ресете - дешёво и не мешает
                # внутридневному кэшированию.
                _cache.clear()
                _news_cache.clear()
            if is_trading_day and hour == 9 and minute < 2:
                _last_broadcast_signals = set()
                _last_futures_signals   = set()
                _last_news_signals      = set()
                _pd_sent.clear()
            if is_trading_day and hour == 19 and minute < 2:
                _last_broadcast_signals = set()
                _last_futures_signals   = set()
                _last_news_signals      = set()

            if is_trading_day and hour == 23 and 34 <= minute <= 36:
                for chat_id in SCANNER_CHAT_IDS:
                    try:
                        await app.bot.send_message(
                            chat_id,
                            "🚨 <b>ВНИМАНИЕ! До закрытия вечерней сессии осталось 15 минут!</b>\n"
                            "Убедитесь, что все открытые интрадей-сделки закрыты.",
                            parse_mode="HTML"
                        )
                    except Exception as e:
                        logger.warning(f"Failed warning to {chat_id}: {e}")
                await asyncio.sleep(120)
                continue

            if is_trading_time and SCANNER_CHAT_IDS:
                
                async def _safe_scan(name: str, coro):
                    try:
                        await coro  
                    except asyncio.TimeoutError:
                        logger.warning(f"scanner_loop: {name} timeout - пропущен")
                    except Exception as _e:
                        logger.error(f"scanner_loop: {name} error: {type(_e).__name__}: {_e}",
                                     exc_info=True)

                try:
                    _slot = (minute // SCAN_GRID_MIN) * SCAN_GRID_MIN
                    _first = _scanner_state["first"]
                    _scanner_state["first"] = False
                    _jobs = []
                    if _first or _slot % 15 == 0:      # сразу после закрытия 15m-свечи
                        _jobs.append(_safe_scan("stocks",    run_scanner_broadcast(app)))
                        _jobs.append(_safe_scan("shadow_v2", run_shadow_scanner_v2(app)))
                    if _first or _slot % 10 == 0:      # как и раньше - раз в 10 минут
                        _jobs.append(_safe_scan("futures",   run_futures_broadcast(app)))
                        _jobs.append(_safe_scan("pump_dump", run_pump_dump_broadcast(app, tf="15m")))
                    _jobs.append(_safe_scan("pullback_shadow", run_pullback_shadow(app, scan=(_first or _slot % 15 == 0))))
                    _jobs.append(_safe_scan("stats_hub", run_stats_hub(app)))
                    _jobs.append(_safe_scan("tls_maintain", run_tls_maintain(app)))
                    if _jobs:
                        await asyncio.gather(*_jobs)
                    
                    if _scanner_failure_state["was_failing"]:
                        await _notify_scanner_issue(
                            app,
                            "✅ <b>Сканер восстановился</b>\n"
                            "Сигналы снова приходят вовремя."
                        )
                        _scanner_failure_state["was_failing"] = False
                    _scanner_failure_state["consecutive_failures"] = 0

                except Exception as _gather_err:
                    logger.error(f"scanner_loop: gather error: {_gather_err}", exc_info=True)
                    _scanner_failure_state["consecutive_failures"] += 1
                    now_ts = time.time()
                    since_last_notify = now_ts - _scanner_failure_state["last_failure_notify_ts"]
                    if since_last_notify >= SCANNER_FAILURE_NOTIFY_COOLDOWN:
                        n = _scanner_failure_state["consecutive_failures"]
                        await _notify_scanner_issue(
                            app,
                            f"⚠️ <b>Цикл сканирования пропущен</b>\n"
                            f"Скан упал с ошибкой - пропущено циклов: {n}.\n"
                            f"Сигналы могут не приходить до следующего успешного цикла."
                        )
                        _scanner_failure_state["last_failure_notify_ts"] = now_ts
                        _scanner_failure_state["was_failing"] = True
            else:
                if not is_trading_time:
                    _last_broadcast_signals = set()
                    _last_futures_signals   = set()
                    _last_news_signals      = set()
                    _pd_sent.clear()

        except Exception as e:
            logger.error(f"Error in scanner loop: {e}", exc_info=True)
            _scanner_failure_state["consecutive_failures"] += 1
            now_ts = time.time()
            since_last_notify = now_ts - _scanner_failure_state["last_failure_notify_ts"]
            if SCANNER_CHAT_IDS and since_last_notify >= SCANNER_FAILURE_NOTIFY_COOLDOWN:
                n = _scanner_failure_state["consecutive_failures"]
                await _notify_scanner_issue(
                    app,
                    f"🔴 <b>Ошибка в цикле сканера</b>\n"
                    f"Скан упал с ошибкой ({type(e).__name__}) - пропущено циклов: {n}.\n"
                    f"Бот продолжит попытки каждые 30 минут."
                )
                _scanner_failure_state["last_failure_notify_ts"] = now_ts
                _scanner_failure_state["was_failing"] = True

        await asyncio.sleep(_seconds_to_next_scan())

async def handle_message(update: Update, context: ContextTypes.DEFAULT_TYPE):
    global MAIN_MENU_KEYBOARD, MENU_BUTTON_LABELS
    raw_text = update.message.text.strip()
    chat_id  = update.effective_chat.id

    awaiting_key = context.chat_data.get("awaiting_setting")
    awaiting_ts  = context.chat_data.get("awaiting_setting_ts", 0)
    is_stale     = (time.time() - awaiting_ts) > 300  
    is_menu_button = raw_text in MENU_BUTTON_LABELS
    is_command     = raw_text.startswith("/")

    if awaiting_key and is_stale:
        context.chat_data.pop("awaiting_setting", None)
        context.chat_data.pop("awaiting_setting_ts", None)
        awaiting_key = None

    if awaiting_key and not is_menu_button and not is_command:
        try:
            new_value = float(raw_text.replace(",", "."))
        except ValueError:
            await update.message.reply_text(
                "❌ Нужно числовое значение (например: 5 или 1.5). Попробуй снова, "
                "или отправь /settings чтобы отменить."
            )
            return
        _err = validate_bot_setting(awaiting_key, new_value)
        if _err or not _settings_allowed(update.effective_chat.id, awaiting_key):
            context.chat_data.pop("awaiting_setting", None)
            context.chat_data.pop("awaiting_setting_ts", None)
            await update.message.reply_text(f"❌ Не сохранено: {_err or 'только администратор'}")
            return
        ok = set_bot_setting(awaiting_key, new_value)
        context.chat_data.pop("awaiting_setting", None)
        context.chat_data.pop("awaiting_setting_ts", None)
        if ok:
            label = BOT_SETTINGS_LABELS.get(awaiting_key, awaiting_key)
            await update.message.reply_text(
                f"✅ <b>{label}</b> изменено на <b>{new_value}</b>.\n"
                f"Открой /settings чтобы увидеть все текущие значения.",
                parse_mode="HTML"
            )
        else:
            await update.message.reply_text(
                "❌ Не удалось сохранить - проверь что Redis подключён."
            )
        return

    if raw_text in AI_MENU_LABELS:
        new_state = not get_ai_enabled()
        set_ai_enabled(new_state)
        MAIN_MENU_KEYBOARD = _build_main_menu_keyboard()
        MENU_BUTTON_LABELS = {
            btn.text for row in MAIN_MENU_KEYBOARD.keyboard for btn in row
        }
        icon = "🟢" if new_state else "🔴"
        status = "включены" if new_state else "выключены"
        await update.message.reply_text(
            f"{icon} <b>Все ИИ-функции {status}</b>"
            f"{'Бот будет использовать Gemini + Groq + OpenRouter для анализа новостей и сигналов.' if new_state else 'Сканер работает по технике без ИИ. Новости не классифицируются.'}",
            parse_mode="HTML",
            reply_markup=MAIN_MENU_KEYBOARD
        )
        return

    if raw_text in WEEKEND_MENU_LABELS:
        await cmd_weekend_toggle(update, context)
        return

    menu_actions = {
        "📊 Анализ":     lambda: update.message.reply_text(
            "Введи тикер для анализа, например: <code>SBER</code> или <code>/analyze GAZP</code>",
            parse_mode="HTML"),
        "🔍 Скан":       lambda: cmd_scan(update, context),
        "🗂 Ватчлист":   lambda: cmd_watchlist(update, context),
        "📂 Сделки":     lambda: cmd_trades(update, context),
        "📈 Фьючерсы":   lambda: cmd_futures_list(update, context),
        "🚀 Памп/Дамп":  lambda: cmd_pump_dump(update, context),
        "📅 Календарь":  lambda: cmd_calendar(update, context),
        "⚙️ Режим":      lambda: cmd_mode(update, context),
        "📰 Новости":    lambda: update.message.reply_text(
            "Введи: <code>/news SBER</code> для новостей по тикеру, "
            "или просто <code>/news</code> для общих новостей рынка.",
            parse_mode="HTML"),
        "🔧 Настройки бота": lambda: cmd_settings(update, context),
        "🔍 Диагностика":   lambda: cmd_diagnostics(update, context),
        "📈 Стата сигналов": lambda: cmd_outcome_stats(update, context),
        "ℹ️ Помощь":     lambda: cmd_start(update, context),
        "❌ Скрыть меню": lambda: update.message.reply_text(
            "Меню скрыто. Команда <code>/menu</code> вернёт его обратно.",
            parse_mode="HTML", reply_markup=ReplyKeyboardRemove()),
    }
    if raw_text in menu_actions:
        await menu_actions[raw_text]()
        return

    text       = raw_text.upper()
    is_stock   = text in MOEX_STOCKS
    is_futures = text in FUTURES

    if is_stock or is_futures:
        msg = await update.message.reply_text(
            f"⏳ Анализирую <b>{text}</b>...", parse_mode="HTML")
        mode_cfg = TRADE_MODES[get_user_state(chat_id)["mode"]]
        tf = get_user_state(chat_id)["tf"]
        try:
            result = await (analyze_stock(text, tf, mode_cfg) if is_stock
                            else analyze_futures(text, tf, mode_cfg))
            formatted = format_analysis(result)
            try:
                await msg.edit_text(formatted, parse_mode="HTML")
            except Exception as fmt_err:
                logger.warning(f"HTML format error {text}: {fmt_err}")
                plain = (formatted
                         .replace("<b>","").replace("</b>","")
                         .replace("<i>","").replace("</i>","")
                         .replace("<code>","").replace("</code>",""))
                await msg.edit_text(plain[:4000])
        except Exception as e:
            logger.error(f"handle_message analyze {text}: {e}", exc_info=True)
            await msg.edit_text(
                f"❌ Ошибка анализа <b>{esc(text)}</b>:\n<code>{esc(str(e)[:300])}</code>\n\n"
                f"Проверь /update_figi или попробуй другой TF.",
                parse_mode="HTML")
    else:
        matches = [t for t in list(MOEX_STOCKS.keys()) + list(FUTURES.keys())
                   if t.startswith(text[:3])]
        if matches:
            await update.message.reply_text(
                f"Тикер <code>{esc(text)}</code> не найден.\n"
                f"Возможно: {', '.join(f'<code>{m}</code>' for m in matches[:5])}",
                parse_mode="HTML")

async def health_check(request):
    return web.Response(text="OK", status=200)

async def start_web_server():
    app = web.Application()
    app.router.add_get("/", health_check)
    app.router.add_get("/health", health_check)
    runner = web.AppRunner(app)
    await runner.setup()
    site = web.TCPSite(runner, "0.0.0.0", PORT)
    await site.start()
    logger.info(f"🌐 Healthcheck server started on port {PORT}")

async def _calendar_loop():
    while True:
        count = await auto_update_calendar()
        logger.info(f"Calendar refresh: {count} events")
        await asyncio.sleep(21600)

import signal as _signal

async def _on_shutdown(app):
    """Graceful shutdown - закрываем HTTP сессию и Redis."""
    global _http_session
    logger.info("Shutting down gracefully...")
    if _http_session and not _http_session.closed:
        await _http_session.close()
        logger.info("HTTP session closed")
    r = _get_redis()
    if r:
        try:
            r.close()
        except Exception:
            pass
    logger.info("Shutdown complete")

# ═══════════════════════════════════════════════════════════════════════════
# 🤖 АВТОТОРГОВЛЯ ПО v1 - ПО УМОЛЧАНИЮ ВЫКЛЮЧЕНА
#
# Режимы (кнопки в /autotrade):
#   off      - новых входов нет (открытые позиции доводятся до выхода)
#   dry      - «бумажная» торговля: те же сигналы, те же лимиты и та же логика выходов,
#              но ордера НЕ отправляются, деньги не трогаются
#   sandbox  - реальные запросы к песочнице T-Invest (нужен TINKOFF_SANDBOX_TOKEN)
#   live     - боевой счёт (нужны полный токен, ADMIN_CHAT_ID и Redis - см. /autotrade -> Проверка)
#
# Только LONG, только сигналы v1 со статусом CONFIRMED. Выходы - по модели бота:
# TP1 -> часть позиции + стоп в безубыток, TP2 -> часть + стоп на TP1, TP3 -> остаток;
# тайм-стоп; принудительное закрытие до клиринга/конца сессии.
# Защита: серверный стоп-ордер на бирже + программный стоп (двойной контур), проверка
# остатка на брокере перед любой продажей (чтобы не уйти в непреднамеренный шорт),
# лимит дневного убытка, /panic.
# ═══════════════════════════════════════════════════════════════════════════
import uuid as _uuid
from decimal import Decimal, ROUND_FLOOR, ROUND_CEILING, ROUND_HALF_UP

AT_RK_MODE      = "moex:autotrade:mode"
AT_RK_STATE     = "moex:autotrade:state"
AT_RK_JOURNAL   = "moex:autotrade:journal"
AT_MODES        = ("off", "dry", "sandbox", "live")
AT_SANDBOX_API  = "https://sandbox-invest-public-api.tinkoff.ru/rest"
AT_TOKEN        = os.getenv("TINKOFF_TRADE_TOKEN", "").strip() or TINKOFF_TOKEN
AT_SANDBOX_TOKEN = os.getenv("TINKOFF_SANDBOX_TOKEN", "").strip()
AT_ACCOUNT_ENV  = os.getenv("TINKOFF_ACCOUNT_ID", "").strip()
AT_POLL_SEC          = 15     # период цикла управления позициями
AT_RECONCILE_SEC     = 60     # сверка с брокером
AT_ENTRY_FILL_TIMEOUT = 60    # сек ждём исполнения лимитки входа
AT_COOLDOWN_MIN      = 60     # пауза по тикеру после выхода
AT_FLAT_MAIN         = (18, 30)   # закрыть позиции основной сессии (до клиринга 18:45)
AT_FLAT_EVE          = (23, 40)   # закрыть всё до конца вечерней сессии
AT_ENTRY_CUTOFF_EVE  = (23, 15)   # новые входы вечером - не позже
AT_MODE_TAG = {"dry": "🧪 DRY", "sandbox": "🏖 SANDBOX", "live": "💰 LIVE", "off": "⛔ OFF"}

_at_state: dict | None = None
_at_mode_cache: str | None = None
_AT_LOCK = asyncio.Lock()
_at_brokers: dict = {}
_at_inst_cache: dict = {}
_at_last_reconcile: float = 0.0

# ───────── числа и цены ─────────
def _at_q(price: float) -> dict:
    d = Decimal(str(price))
    units = int(d)
    nano = int((d - units) * Decimal(10) ** 9)
    return {"units": str(units), "nano": nano}

def _at_from_q(q) -> float:
    if not q:
        return 0.0
    try:
        return float(q.get("units", 0) or 0) + float(q.get("nano", 0) or 0) / 1e9
    except Exception:
        return 0.0

def _at_round_step(price: float, step: float, mode: str = "nearest") -> float:
    if not step or step <= 0:
        return float(price)
    d, s = Decimal(str(price)), Decimal(str(step))
    rm = {"floor": ROUND_FLOOR, "ceil": ROUND_CEILING}.get(mode, ROUND_HALF_UP)
    return float((d / s).to_integral_value(rounding=rm) * s)

def at_stage_lots(total: int, f1: float, f2: float) -> tuple[int, int, int]:
    """Лоты по ступеням выхода: TP1 / TP2 / остаток (TP3). Остаток всегда >= 1."""
    q1 = int(total * max(0.0, f1))
    q2 = int(total * max(0.0, f2))
    while q1 + q2 >= total:
        if q2 > 0: q2 -= 1
        elif q1 > 0: q1 -= 1
        else: break
    return q1, q2, total - q1 - q2

# ───────── настройки режима и состояние ─────────
_heal_tried: dict = {}

async def verify_figi(ticker: str, force: bool = False) -> str | None:
    """Сверяет FIGI тикера с брокером (GetInstrumentBy по тикеру) и чинит MOEX_STOCKS в памяти + Redis. Возвращает новый FIGI или None."""
    info = MOEX_STOCKS.get(ticker)
    if not info or (not force and time.time() - _heal_tried.get(ticker, 0) < 3600):
        return None
    _heal_tried[ticker] = time.time()
    for cls in ("TQBR", "TQBD", "SMAL"):
        ok, d = await _at_call("read", "InstrumentsService", "GetInstrumentBy",
                               {"idType": "INSTRUMENT_ID_TYPE_TICKER", "classCode": cls, "id": ticker})
        i = (d.get("instrument") or {}) if ok else {}
        new = i.get("figi") or i.get("uid")
        if new:
            if new != info[0]:
                MOEX_STOCKS[ticker] = (new,) + tuple(info[1:])
                _at_inst_cache.pop(ticker, None)
                logger.warning(f"FIGI {ticker}: {info[0]} -> {new} ({cls}) - устаревший идентификатор заменён")
                try:
                    _rset(f"moex:figi:{ticker}", new)
                except Exception:
                    pass
                return new
            return None
    logger.warning(f"FIGI {ticker}: брокер не нашёл инструмент ни в одном режиме торгов")
    return None

async def heal_figi(figi: str) -> str | None:
    tk = next((t for t, v in MOEX_STOCKS.items() if v[0] == figi), None)
    return await verify_figi(tk) if tk else None

def apply_figi_overrides() -> int:
    """При старте подставляет исправленные FIGI, сохранённые ранее."""
    n = 0
    for tk, info in list(MOEX_STOCKS.items()):
        try:
            v = _rget(f"moex:figi:{tk}")
        except Exception:
            v = None
        if v and v != info[0]:
            MOEX_STOCKS[tk] = (v,) + tuple(info[1:])
            n += 1
    return n

def at_get_mode() -> str:
    global _at_mode_cache
    if _at_mode_cache is None:
        raw = (_rget(AT_RK_MODE) or "off").strip().lower()
        _at_mode_cache = raw if raw in AT_MODES else "off"
    return _at_mode_cache

def at_set_mode(mode: str) -> None:
    global _at_mode_cache
    mode = mode if mode in AT_MODES else "off"
    _at_mode_cache = mode
    _rset(AT_RK_MODE, mode)

def _at_blank_state() -> dict:
    return {"positions": {}, "closed": [], "day": "", "day_start_equity": 0.0, "realized_today": 0.0,
            "paused": "", "last_exit": {}, "dry_realized_total": 0.0}

def _at_get_state() -> dict:
    global _at_state
    if _at_state is None:
        st = _at_blank_state()
        raw = _rget(AT_RK_STATE)
        if raw:
            try:
                st.update(json.loads(raw))
            except Exception as e:
                logger.warning(f"autotrade: не прочитал состояние: {e}")
        _at_state = st
    return _at_state

def _at_save() -> None:
    try:
        _rset(AT_RK_STATE, json.dumps(_at_get_state(), ensure_ascii=False))
    except Exception as e:
        logger.warning(f"autotrade: не сохранил состояние: {e}")

def _at_journal(event: str, **kw) -> None:
    try:
        _rpush_log(AT_RK_JOURNAL, {"ts": datetime.now(timezone.utc).isoformat(timespec="seconds"),
                                   "event": event, **kw}, max_len=2000)
    except Exception:
        pass

def _at_roll_day() -> None:
    st = _at_get_state()
    today = msk_now().strftime("%Y-%m-%d")
    if st.get("day") != today:
        st["day"] = today
        st["realized_today"] = 0.0
        st["paused"] = ""
        st["day_start_equity"] = 0.0
        _at_save()

_AT_INSTANCE_ID = f"{os.getenv('RAILWAY_REPLICA_ID') or os.getenv('HOSTNAME') or 'local'}-{os.getpid()}-{int(time.time())}"
_AT_LEAD = {"was": None}
AT_LEADER_TTL = 45

def _at_is_leader(for_entry: bool = False) -> bool:
    """Только один процесс (например, при редеплое на Railway) ведёт позиции и открывает новые. Замок в Redis с TTL.
    Нет Redis или ошибка -> True (иначе при сбое Redis позиции остались бы без присмотра)."""
    r = _get_redis()
    if r is None:
        return True
    key = AT_RK_STATE + ":leader"
    try:
        if r.set(key, _AT_INSTANCE_ID, nx=True, ex=AT_LEADER_TTL):
            return True
        if r.get(key) == _AT_INSTANCE_ID:
            r.expire(key, AT_LEADER_TTL)
            return True
        return False
    except Exception as e:
        logger.warning(f"autotrade leader lock: {e}")
        return not for_entry          # v51: управлять уже открытыми можно (иначе останутся без присмотра), открывать новые - нельзя

async def _at_notify(app, text: str) -> None:
    try:
        if ADMIN_CHAT_ID:
            await app.bot.send_message(int(ADMIN_CHAT_ID), text, parse_mode="HTML")
    except Exception as e:
        logger.warning(f"autotrade notify: {e}")

# ───────── REST ─────────
async def _at_call(mode: str, service: str, method: str, body: dict) -> tuple[bool, dict]:
    """mode: read (рыночные данные, боевой хост + обычный токен) | live | sandbox.
    Хост: основной, при сетевой ошибке (не HTTP-ответе) - тот же путь на домене tbank.ru (Т-Банк перенёс API)."""
    if mode == "sandbox":
        base, token = AT_SANDBOX_API, AT_SANDBOX_TOKEN
    elif mode == "live":
        base, token = TINKOFF_API, AT_TOKEN
    else:
        base, token = TINKOFF_API, TINKOFF_TOKEN
    if not token:
        return False, {"message": "нет токена"}
    bases = [base] + ([base.replace("tinkoff.ru", "tbank.ru")] if "tinkoff.ru" in base else [])
    last_err = ""
    for b_ in bases:
        url = f"{b_}/tinkoff.public.invest.api.contract.v1.{service}/{method}"
        try:
            await _at_rate_limiter.acquire()
            async with _get_http_session().post(
                url, headers={"Authorization": f"Bearer {token}", "Content-Type": "application/json"},
                json=body, timeout=aiohttp.ClientTimeout(total=15)
            ) as r:
                txt = await r.text()
                try:
                    data = json.loads(txt) if txt else {}
                except Exception:
                    data = {"raw": txt[:300]}
                if r.status != 200:
                    msg = data.get("message") or data.get("description") or txt[:200]
                    logger.warning(f"autotrade {service}/{method} [{mode}]: HTTP {r.status} {msg}")
                    return False, {"status": r.status, "code": data.get("code"), "message": msg}
                return True, data
        except Exception as e:
            last_err = f"{type(e).__name__}: {e}"
            logger.warning(f"autotrade {service}/{method} [{mode}] {b_}: {last_err}")
    return False, {"message": last_err or "нет ответа"}

async def at_instrument(ticker: str) -> dict | None:
    """Лот, шаг цены, ставки риска, флаги доступности. Кэш 12 часов."""
    c = _at_inst_cache.get(ticker)
    if c and time.time() - c["ts"] < 12 * 3600:
        return c["inst"]
    info = MOEX_STOCKS.get(ticker)
    if not info:
        return None
    figi = info[0]
    ok, d = await _at_call("read", "InstrumentsService", "GetInstrumentBy", {
        "idType": "INSTRUMENT_ID_TYPE_FIGI" if figi.startswith("BBG") else "INSTRUMENT_ID_TYPE_UID", "id": figi})
    if not ok:
        return None
    i = d.get("instrument") or {}
    try:
        inst = {
            "ticker": ticker, "figi": figi, "uid": i.get("uid") or "",
            "lot": int(i.get("lot") or 0),
            "step": _at_from_q(i.get("minPriceIncrement")),
            "dlong": _at_from_q(i.get("dlong")), "dlong_min": _at_from_q(i.get("dlongMin")),
            "buy_ok": bool(i.get("buyAvailableFlag", True)),
            "sell_ok": bool(i.get("sellAvailableFlag", True)),
            "api_ok": bool(i.get("apiTradeAvailableFlag", True)),
        }
    except Exception:
        return None
    if inst["lot"] <= 0 or inst["step"] <= 0:
        return None
    _at_inst_cache[ticker] = {"ts": time.time(), "inst": inst}
    return inst

# ───────── брокеры ─────────
_AT_TERMINAL = ("EXECUTION_REPORT_STATUS_FILL", "EXECUTION_REPORT_STATUS_CANCELLED", "EXECUTION_REPORT_STATUS_REJECTED")

class AtDryBroker:
    """Бумажная торговля: ничего не отправляет, считает по текущим ценам с небольшим проскальзыванием."""
    mode = "dry"
    SLIP = 0.0003
    async def equity(self) -> float:
        return float(get_bot_settings().get("autotrade_dry_equity", 10000)) + float(_at_get_state().get("dry_realized_total", 0))
    async def margin(self):
        return None
    async def buy_limit(self, inst, lots, limit_price, ref_price):
        px = min(limit_price, ref_price * (1 + self.SLIP))
        return lots, px, "", None
    async def order_state(self, oid):
        return None
    async def cancel_order(self, oid) -> bool:
        return True
    async def sell(self, inst, lots, ref_price):
        return lots, ref_price * (1 - self.SLIP), ""
    async def place_stop(self, inst, lots, stop_price, expire_iso):
        return "dry-stop"
    async def cancel_stop(self, stop_id) -> bool:
        return True
    async def stop_active(self, stop_id):
        return None
    async def position_lots(self, inst, available: bool = False):
        return None
    async def max_buy_lots(self, inst, price):
        return None

class AtTinkoffBroker:
    """Боевой счёт или песочница T-Invest (одинаковые методы, разный хост и токен)."""
    def __init__(self, mode: str, account_id: str):
        self.mode, self.acc = mode, account_id

    async def _call(self, service, method, body):
        return await _at_call(self.mode, service, method, body)

    async def equity(self) -> float | None:
        ok, d = await self._call("OperationsService", "GetPortfolio", {"accountId": self.acc, "currency": "RUB"})
        if not ok:
            return None
        return _at_from_q(d.get("totalAmountPortfolio")) or None

    async def margin(self) -> dict | None:
        ok, d = await self._call("UsersService", "GetMarginAttributes", {"accountId": self.acc})   # в песочнице тоже (док. T-Invest API)
        if not ok:
            return None
        return {"liquid": _at_from_q(d.get("liquidPortfolio")), "starting": _at_from_q(d.get("startingMargin")),
                "minimal": _at_from_q(d.get("minimalMargin")), "level": _at_from_q(d.get("fundsSufficiencyLevel")),
                "missing": _at_from_q(d.get("amountOfMissingFunds"))}

    async def max_buy_lots(self, inst, price: float) -> dict | None:
        """OrdersService/GetMaxLots: сколько лотов брокер разрешает купить по этой цене - на свои деньги (own) и с учётом
        маржинального кредитования (margin). Это РАСЧЁТ БРОКЕРА по ставкам риска вашего счёта - надёжнее оценки по dlong."""
        if self.mode == "sandbox":
            return None
        ok, d = await self._call("OrdersService", "GetMaxLots", {"accountId": self.acc, "instrumentId": inst["figi"], "price": _at_q(price)})
        if not ok:
            return None

        def view(x):
            if not isinstance(x, dict) or not x:
                return None
            try:
                return {"lots": int(x.get("buyMaxLots", 0) or 0), "rub": _at_from_q(x.get("buyMoneyAmount"))}
            except Exception:
                return None
        own, mar = view(d.get("buyLimits")), view(d.get("buyMarginLimits"))
        return {"own": own, "margin": mar} if (own or mar) else None

    async def position_lots(self, inst, available: bool = False) -> int | None:
        """Лотов на счёте. available=True - за вычетом заблокированных под активные заявки (для продажи)."""
        ok, d = await self._call("OperationsService", "GetPositions", {"accountId": self.acc})
        if not ok:
            return None
        for sec in d.get("securities", []) or []:
            if sec.get("figi") == inst["figi"] or (inst.get("uid") and sec.get("instrumentUid") == inst["uid"]):
                try:
                    qty = float(sec.get("balance", 0) or 0)
                    if available:
                        qty -= float(sec.get("blocked", 0) or 0)
                    return max(0, int(qty) // inst["lot"])
                except Exception:
                    return None
        return 0

    async def _poll_order(self, order_id: str, timeout: float) -> dict:
        t0, last = time.time(), {}
        while time.time() - t0 < timeout:
            await asyncio.sleep(3)
            ok, d = await self._call("OrdersService", "GetOrderState",
                                     {"accountId": self.acc, "orderId": order_id, "priceType": "PRICE_TYPE_CURRENCY"})
            if not ok:
                continue
            last = d
            if d.get("executionReportStatus") in ("EXECUTION_REPORT_STATUS_FILL", "EXECUTION_REPORT_STATUS_REJECTED",
                                                   "EXECUTION_REPORT_STATUS_CANCELLED"):
                break
        return last

    @staticmethod
    def _filled(state: dict, fallback_px: float) -> tuple[int, float]:
        try:
            lots = int(state.get("lotsExecuted", 0) or 0)
        except Exception:
            lots = 0
        px = _at_from_q(state.get("averagePositionPrice")) or _at_from_q(state.get("executedOrderPrice")) or fallback_px
        return lots, px

    async def order_state(self, oid) -> dict | None:
        ok, d = await self._call("OrdersService", "GetOrderState", {"accountId": self.acc, "orderId": oid, "priceType": "PRICE_TYPE_CURRENCY"})
        if not ok:
            return None
        n, px = self._filled(d, 0.0)
        return {"status": d.get("executionReportStatus", ""), "executed": n, "avg": px}

    async def cancel_order(self, oid) -> bool:
        ok, _ = await self._call("OrdersService", "CancelOrder", {"accountId": self.acc, "orderId": oid})
        return ok

    async def _cancel_and_confirm(self, oid: str):
        """Отмена заявки с ПРОВЕРКОЙ: результат CancelOrder сам по себе ничего не гарантирует, смотрим статус заявки.
        Пока она не FILL/CANCELLED/REJECTED - она может доисполниться позже и дать лишние лоты без стопа."""
        last: dict = {}
        for _ in range(4):
            await self.cancel_order(oid)
            ok2, st2 = await self._call("OrdersService", "GetOrderState", {"accountId": self.acc, "orderId": oid, "priceType": "PRICE_TYPE_CURRENCY"})
            if ok2:
                last = st2
            if last.get("executionReportStatus") in _AT_TERMINAL:
                return last, True
            await asyncio.sleep(1.5)
        return last, False

    async def buy_limit(self, inst, lots, limit_price, ref_price):
        """(исполнено лотов, средняя цена, ошибка, id «хвоста»). Хвост - заявка, отмена которой не подтверждена: за ней следит менеджер."""
        ok, d = await self._call("OrdersService", "PostOrder", {
            "instrumentId": inst["figi"], "quantity": str(lots), "price": _at_q(limit_price),
            "direction": "ORDER_DIRECTION_BUY", "accountId": self.acc, "orderType": "ORDER_TYPE_LIMIT",
            "orderId": str(_uuid.uuid4()), "confirmMarginTrade": True})
        if not ok:
            return 0, 0.0, d.get("message", "ошибка PostOrder"), None
        oid = d.get("orderId")
        if not oid:
            return 0, 0.0, "брокер не вернул orderId", None
        state = await self._poll_order(oid, AT_ENTRY_FILL_TIMEOUT)
        done = state.get("executionReportStatus") == "EXECUTION_REPORT_STATUS_FILL"
        if not done:
            state, done = await self._cancel_and_confirm(oid)
        n, px = self._filled(state, limit_price)
        return n, px, "", (None if done else oid)

    async def sell(self, inst, lots, ref_price):
        have = await self.position_lots(inst, available=True)
        if have is not None:
            lots = min(lots, have)       # НИКОГДА не продаём больше, чем есть (иначе - непреднамеренный шорт)
            if lots <= 0:
                return 0, 0.0, "no_position"
        body = {"instrumentId": inst["figi"], "quantity": str(lots), "direction": "ORDER_DIRECTION_SELL",
                "accountId": self.acc, "orderType": "ORDER_TYPE_MARKET", "orderId": str(_uuid.uuid4())}
        ok, d = await self._call("OrdersService", "PostOrder", body)
        if not ok:   # fallback: «маркетабельная» лимитка на 0.4% ниже рынка
            lp = _at_round_step(ref_price * 0.996, inst["step"], "floor")
            body.update({"orderType": "ORDER_TYPE_LIMIT", "price": _at_q(lp), "orderId": str(_uuid.uuid4())})
            ok, d = await self._call("OrdersService", "PostOrder", body)
            if not ok:
                return 0, 0.0, d.get("message", "ошибка PostOrder")
        if not d.get("orderId"):
            return 0, 0.0, "брокер не вернул orderId"
        state = await self._poll_order(d.get("orderId"), 20)
        n, px = self._filled(state, ref_price)
        return n, px, ""

    _sb_stop_fail_ts = 0.0              # когда песочница последний раз отказала в стоп-заявке

    async def place_stop(self, inst, lots, stop_price, expire_iso):
        # Песочница T-Invest поддерживает стоп-заявки. Если она всё же отказала - 6 часов работаем с программным стопом менеджера.
        if self.mode == "sandbox" and time.time() - AtTinkoffBroker._sb_stop_fail_ts < 6 * 3600:
            return "sandbox-soft"
        sp = _at_round_step(stop_price, inst["step"], "nearest")
        base = {"instrumentId": inst["figi"], "quantity": str(lots), "stopPrice": _at_q(sp),
                "direction": "STOP_ORDER_DIRECTION_SELL", "accountId": self.acc,
                "expirationType": "STOP_ORDER_EXPIRATION_TYPE_GOOD_TILL_DATE", "expireDate": expire_iso}
        ok, d = await self._call("StopOrdersService", "PostStopOrder", {
            **base, "stopOrderType": "STOP_ORDER_TYPE_STOP_LOSS",
            "exchangeOrderType": "EXCHANGE_ORDER_TYPE_MARKET", "orderId": str(_uuid.uuid4())})
        if not ok:   # fallback: стоп-лимит с запасом 0.5%
            lp = _at_round_step(sp * 0.995, inst["step"], "floor")
            ok, d = await self._call("StopOrdersService", "PostStopOrder", {
                **base, "stopOrderType": "STOP_ORDER_TYPE_STOP_LIMIT", "price": _at_q(lp),
                "exchangeOrderType": "EXCHANGE_ORDER_TYPE_LIMIT", "orderId": str(_uuid.uuid4())})
        sid = d.get("stopOrderId") if ok else None
        if sid is None and self.mode == "sandbox":
            AtTinkoffBroker._sb_stop_fail_ts = time.time()
            logger.warning("autotrade: песочница не приняла стоп-заявку - работаю с программным стопом (повтор через 6 ч)")
            return "sandbox-soft"
        return sid

    async def cancel_stop(self, stop_id) -> bool:
        if stop_id == "sandbox-soft":
            return True
        ok, _ = await self._call("StopOrdersService", "CancelStopOrder", {"accountId": self.acc, "stopOrderId": stop_id})
        return ok

    async def stop_active(self, stop_id):
        if stop_id == "sandbox-soft":
            return None
        ok, d = await self._call("StopOrdersService", "GetStopOrders",
                                 {"accountId": self.acc, "status": "STOP_ORDER_STATUS_ACTIVE"})
        if not ok:
            return None
        return any(o.get("stopOrderId") == stop_id for o in d.get("stopOrders", []) or [])

async def _at_resolve_account(mode: str) -> tuple[str | None, str]:
    """(account_id, пояснение). Боевой: TINKOFF_ACCOUNT_ID или единственный открытый брокерский счёт."""
    ok, d = await _at_call(mode, "UsersService", "GetAccounts", {})
    if not ok:
        return None, f"GetAccounts: {d.get('message', 'ошибка')}"
    accs = [a for a in d.get("accounts", []) or [] if a.get("status") == "ACCOUNT_STATUS_OPEN"]
    if mode == "sandbox":
        if accs:
            return accs[0]["id"], "песочница"
        ok, d2 = await _at_call("sandbox", "SandboxService", "OpenSandboxAccount", {})
        if not ok:
            return None, f"OpenSandboxAccount: {d2.get('message')}"
        acc = d2.get("accountId")
        await _at_call("sandbox", "SandboxService", "SandboxPayIn",
                       {"accountId": acc, "amount": {"currency": "rub", "units": "10000", "nano": 0}})
        return acc, "открыт новый счёт песочницы (+10 000 ₽)"
    if AT_ACCOUNT_ENV:
        if any(a["id"] == AT_ACCOUNT_ENV for a in accs):
            return AT_ACCOUNT_ENV, "из TINKOFF_ACCOUNT_ID"
        return None, "TINKOFF_ACCOUNT_ID не найден среди открытых счетов токена"
    brokers = [a for a in accs if a.get("type") == "ACCOUNT_TYPE_TINKOFF"]
    if len(brokers) == 1:
        return brokers[0]["id"], "единственный брокерский счёт"
    return None, f"найдено брокерских счетов: {len(brokers)} - укажи TINKOFF_ACCOUNT_ID"

async def at_get_broker(mode: str):
    if mode == "dry":
        return AtDryBroker()
    b = _at_brokers.get(mode)
    if b:
        return b
    acc, _ = await _at_resolve_account(mode)
    if not acc:
        return None
    b = AtTinkoffBroker(mode, acc)
    _at_brokers[mode] = b
    return b

# ───────── ЛОГИКА ВЫХОДА (чистая функция - покрыта тестами) ─────────
def at_decide(pos: dict, price: float, now: datetime, st: dict) -> list[dict]:
    """Что делать с позицией при текущей цене. Только LONG. Приоритет: стоп -> принудительное
    закрытие по времени -> тайм-стоп -> уровни TP."""
    if pos.get("state") == "closing":
        return [{"type": "exit_all", "reason": pos.get("close_reason", "EXIT")}]
    stage = int(pos.get("stage", 0))
    if price <= pos["sl"]:
        return [{"type": "exit_all", "reason": {0: "SL", 1: "SL_BE", 2: "SL_TP1"}.get(stage, "SL")}]

    t = now.hour * 60 + now.minute
    if now.weekday() < 5:
        if t >= AT_FLAT_EVE[0] * 60 + AT_FLAT_EVE[1]:
            return [{"type": "exit_all", "reason": "EOD"}]
        if (int(st.get("autotrade_flat_before_clearing", 1) or 0)
                and 9 * 60 <= t < 19 * 60 and t >= AT_FLAT_MAIN[0] * 60 + AT_FLAT_MAIN[1]):
            return [{"type": "exit_all", "reason": "EOD"}]

    if stage == 0:
        n = int(st.get("time_stop_candles", 5) or 0)
        risk = pos["entry"] - pos["sl_orig"]
        if n > 0 and risk > 0 and (now.timestamp() - pos["opened_ts"]) / 60 >= n * 15:
            if (price - pos["entry"]) / risk < float(st.get("time_stop_min_r", 0.3) or 0):
                return [{"type": "exit_all", "reason": "TIMEOUT"}]

    actions, s = [], stage
    while True:
        if s == 0 and pos.get("tp1") and price >= pos["tp1"]:
            actions.append({"type": "partial", "level": 1, "lots": pos["q1"], "new_sl": pos["entry"]}); s = 1; continue
        if s == 1 and pos.get("tp2") and price >= pos["tp2"]:
            actions.append({"type": "partial", "level": 2, "lots": pos["q2"], "new_sl": pos["tp1"]}); s = 2; continue
        if s == 2 and pos.get("tp3") and price >= pos["tp3"]:
            actions.append({"type": "exit_all", "reason": "TP3"})
        break
    return actions

def _at_stop_expire_iso() -> str:
    """Серверный стоп живёт до 23:59 МСК текущего дня - даже если бот умрёт, «осиротевший» стоп не переживёт ночь."""
    d = msk_now().replace(hour=23, minute=59, second=0, microsecond=0)
    return d.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")

# ───────── исполнение действий ─────────
def _at_inst_of(pos: dict) -> dict:
    return {"ticker": pos["ticker"], "figi": pos["figi"], "uid": pos.get("uid", ""), "lot": pos["lot"], "step": pos["step"]}

async def _at_finalize(app, pos: dict, reason: str, price: float) -> None:
    st = _at_get_state()
    shares = pos["lots_total"] * pos["lot"]
    gross_rub = pos["realized_rub"]
    fee_pct = float(get_bot_settings().get("autotrade_fee_pct", 0.05) or 0)
    base = pos["entry"] * shares if shares and pos["entry"] else 0.0
    fees_rub = fee_pct / 100 * (2 * base + gross_rub) if base else 0.0      # вход + выход (оборот выхода ≈ вход + результат)
    pnl_rub = gross_rub - fees_rub
    pnl_pct = pnl_rub / base * 100 if base else 0.0
    st["realized_today"] = st.get("realized_today", 0.0) + pnl_rub
    if pos["mode"] == "dry":
        st["dry_realized_total"] = st.get("dry_realized_total", 0.0) + pnl_rub
    st["last_exit"][pos["ticker"]] = time.time()
    st["closed"].append({"ticker": pos["ticker"], "mode": pos["mode"], "reason": reason, "pnl_rub": round(pnl_rub, 2),
                         "pnl_pct": round(pnl_pct, 3), "fees_rub": round(fees_rub, 2),
                         "ts": datetime.now(timezone.utc).isoformat(timespec="seconds")})
    st["closed"] = st["closed"][-200:]
    st["positions"].pop(pos["id"], None)
    _at_save()
    _at_journal("close", ticker=pos["ticker"], mode=pos["mode"], reason=reason, pnl_rub=round(pnl_rub, 2), pnl_pct=round(pnl_pct, 2))
    icon = "🟢" if pnl_rub > 0 else ("🔴" if pnl_rub < 0 else "⚪")
    names = {"SL": "стоп-лосс", "SL_BE": "стоп в безубытке", "SL_TP1": "стоп на TP1", "TP3": "TP3", "EOD": "конец сессии/клиринг",
             "TIMEOUT": "тайм-стоп", "PANIC": "аварийное закрытие", "STOP_FAIL": "не удалось выставить стоп - закрыто",
             "EXT_STOP": "закрыто вне бота (сработал стоп/продано вручную)", "STOP_LOST": "стоп пропал - закрыто"}
    await _at_notify(app, f"{icon} <b>[{AT_MODE_TAG.get(pos['mode'])}] {pos['ticker']} закрыт</b> - {names.get(reason, reason)}\n"
                          f"Результат: <b>{pnl_rub:+.0f} ₽ ({pnl_pct:+.2f}%)</b> | вход {fmt_price(pos['entry'])} ₽\n"
                          f"<i>Комиссия учтена оценочно: {fees_rub:.1f} ₽ ({fee_pct:g}% за сторону).</i>")

async def _at_cancel_stop_verified(broker, pos: dict) -> bool:
    """Снять серверный стоп и УБЕДИТЬСЯ, что он снят (или уже не активен). Иначе остаток стопа может позже сработать
    по уже проданным бумагам (на маржинальном счёте - непреднамеренный шорт)."""
    sid = pos.get("stop_id")
    if not sid or sid in ("dry-stop", "sandbox-soft"):
        pos["stop_id"] = None
        return True
    for _ in range(3):
        okc = await broker.cancel_stop(sid)
        act = await broker.stop_active(sid)
        if okc or act is False:
            pos["stop_id"] = None
            return True
        await asyncio.sleep(1.0)
    return False

async def _at_register_stale_stop(app, pos: dict) -> None:
    st = _at_get_state()
    rec = {"mode": pos["mode"], "stop_id": pos["stop_id"], "ticker": pos["ticker"]}
    if rec not in st.setdefault("stale_stops", []):
        st["stale_stops"].append(rec)
        await _at_notify(app, f"⚠️ <b>{pos['ticker']}</b>: не удалось снять стоп-заявку на бирже. Бот будет повторять попытку; "
                              f"если она останется - снимите её в приложении (иначе может сработать по уже проданным бумагам).")
    pos["stop_id"] = None

async def _at_exit_all(app, broker, pos: dict, reason: str, price: float) -> None:
    pos["state"], pos["close_reason"] = "closing", reason
    if pos.get("stop_id"):
        if not await _at_cancel_stop_verified(broker, pos):
            await _at_register_stale_stop(app, pos)       # выход важнее: продаём, а снятие стопа повторяется отдельно
    sold, avg, err = await broker.sell(_at_inst_of(pos), pos["lots_left"], price)
    if sold > 0:
        pos["realized_rub"] += (avg - pos["entry"]) * sold * pos["lot"]
        pos["lots_left"] -= sold
    if err == "no_position":      # на брокере уже пусто (серверный стоп сработал) - досчитываем по оценке
        est = min(price, pos["sl"]) if price <= pos["sl"] * 1.003 else price
        pos["realized_rub"] += (est - pos["entry"]) * pos["lots_left"] * pos["lot"]
        pos["lots_left"] = 0
        reason = "EXT_STOP" if reason in ("SL", "SL_BE", "SL_TP1") else reason
    if pos["lots_left"] <= 0:
        await _at_finalize(app, pos, reason, price)
    else:
        _at_save()
        logger.warning(f"autotrade: {pos['ticker']} выход неполный, осталось {pos['lots_left']} лот, повтор в следующем цикле ({err})")

async def _at_partial(app, broker, pos: dict, act: dict, price: float) -> None:
    lots, new_sl, level = act["lots"], act["new_sl"], act["level"]
    old_sl = pos["sl"]
    if pos.get("stop_id"):
        if not await _at_cancel_stop_verified(broker, pos):
            # старый стоп (на весь объём) не снят: продавать часть сейчас нельзя - он мог бы потом продать лишнее. Повтор в следующем цикле.
            if not pos.get("cancel_warned"):
                pos["cancel_warned"] = True
                await _at_notify(app, f"⚠️ {pos['ticker']}: не могу снять стоп на бирже перед частичной продажей, повторю в следующем цикле")
            return
    sold = 0
    if lots > 0:
        sold, avg, err = await broker.sell(_at_inst_of(pos), min(lots, pos["lots_left"]), price)
        if sold > 0:
            pos["realized_rub"] += (avg - pos["entry"]) * sold * pos["lot"]
            pos["lots_left"] -= sold
        if sold == 0:   # частичная продажа не прошла - стоп возвращаем как был, повторим в следующем цикле
            sid = await broker.place_stop(_at_inst_of(pos), pos["lots_left"], old_sl, _at_stop_expire_iso())
            if sid:
                pos["stop_id"] = sid
                _at_save()
                return
            return await _at_exit_all(app, broker, pos, "STOP_FAIL", price)
    pos["stage"], pos["sl"] = level, new_sl
    if pos["lots_left"] > 0:
        if price <= new_sl:
            return await _at_exit_all(app, broker, pos, {1: "SL_BE", 2: "SL_TP1"}[level], price)
        sid = await broker.place_stop(_at_inst_of(pos), pos["lots_left"], new_sl, _at_stop_expire_iso())
        if not sid:
            return await _at_exit_all(app, broker, pos, "STOP_FAIL", price)
        pos["stop_id"] = sid
    _at_save()
    gain = (price - pos["entry"]) / pos["entry"] * 100
    await _at_notify(app, f"🎯 <b>[{AT_MODE_TAG.get(pos['mode'])}] {pos['ticker']}: TP{level}</b> ({gain:+.2f}%)\n"
                          f"Продано {sold} лот, осталось {pos['lots_left']}. Стоп перенесён на {fmt_price(new_sl)} ₽")

async def _at_settle_pending(app, broker, pos: dict, price: float) -> None:
    """Заявка входа могла остаться активной (отмена не подтвердилась) и доисполниться позже. Доисполненные лоты берём под защиту:
    пересчитываем объём, ступени выхода и ставим стоп на ВЕСЬ остаток. Заявка без исполнения -> слот освобождается."""
    if not pos.get("pending_orders") or pos["mode"] == "dry":
        return
    for po in list(pos["pending_orders"]):
        sdat = await broker.order_state(po["id"])
        if sdat is None:
            continue
        delta = sdat["executed"] - po["seen"]
        if delta > 0:
            po["seen"] = sdat["executed"]
            pos["lots_total"] += delta
            pos["lots_left"] += delta
            if sdat["avg"]:
                pos["entry"] = sdat["avg"]
            if pos["stage"] == 0:
                f1 = float(get_bot_settings().get("partial_tp1_pct", 50)) / 100
                f2 = float(get_bot_settings().get("partial_tp2_pct", 25)) / 100
                pos["q1"], pos["q2"], pos["q3"] = at_stage_lots(pos["lots_left"], f1, f2)
            if pos["state"] == "waiting":
                pos["state"] = "open"
            if pos["state"] == "open":
                if not await _at_cancel_stop_verified(broker, pos):
                    await _at_register_stale_stop(app, pos)
                sid = await broker.place_stop(_at_inst_of(pos), pos["lots_left"], pos["sl"], _at_stop_expire_iso())
                if not sid:
                    await _at_notify(app, f"🚨 <b>{pos['ticker']}</b>: доисполнилось {delta} лот, но стоп на новый объём выставить не удалось - закрываю позицию")
                    return await _at_exit_all(app, broker, pos, "STOP_FAIL", price)
                pos["stop_id"] = sid
            _at_save()
            await _at_notify(app, f"⚠️ <b>{pos['ticker']}</b>: заявка входа доисполнилась после таймаута (+{delta} лот). "
                                  f"Всего {pos['lots_left']} лот, стоп пересчитан на весь объём ({fmt_price(pos['sl'])} ₽).")
        if sdat["status"] in _AT_TERMINAL:
            pos["pending_orders"].remove(po)
        else:
            age = time.time() - po["ts"]
            if age > 120:
                await broker.cancel_order(po["id"])           # повторная попытка отмены
            if age > 900 and not po.get("alerted"):
                po["alerted"] = True
                await _at_notify(app, f"🚨 <b>{pos['ticker']}</b>: заявка входа висит {age / 60:.0f} мин и не отменяется. Снимите её вручную в приложении.")
    if pos["state"] == "waiting" and not pos["pending_orders"]:
        _at_get_state()["positions"].pop(pos["id"], None)
        _at_save()
        await _at_notify(app, f"ℹ️ {pos['ticker']}: заявка входа так и не исполнилась - слот освобождён.")

async def _at_reconcile(app, broker, pos: dict, price: float) -> None:
    """Сверка с брокером: остаток меньше ожидаемого -> стоп сработал/продано вручную; стоп пропал -> переставить;
    остаток БОЛЬШЕ ожидаемого (с учётом того, что уже было на счёте до входа) -> лишние лоты вне защиты - тревога."""
    bl = await broker.position_lots(_at_inst_of(pos))
    if bl is None:
        return
    base = pos.get("baseline_lots")
    if base is not None and not pos.get("pending_orders"):
        extra = bl - base - pos["lots_left"]
        if extra > 0 and extra != pos.get("excess_alerted"):
            pos["excess_alerted"] = extra
            _at_save()
            await _at_notify(app, f"🚨 <b>{pos['ticker']}</b>: на счёте на {extra} лот БОЛЬШЕ, чем ведёт бот (ручная покупка или недоисполнение отмены). "
                                  f"Эти лоты вне защиты бота - у них нет стопа. Проверьте счёт в приложении.")
    if bl < pos["lots_left"]:
        gone = pos["lots_left"] - bl
        est = pos["sl"] if price <= pos["sl"] * 1.003 else price
        pos["realized_rub"] += (est - pos["entry"]) * gone * pos["lot"]
        pos["lots_left"] = bl
        await _at_notify(app, f"⚠️ <b>{pos['ticker']}</b>: на счёте на {gone} лот меньше, чем ожидал бот "
                              f"(сработал серверный стоп или продано вручную). Результат оценочный.")
        if bl == 0:
            if pos.get("stop_id"):
                await broker.cancel_stop(pos["stop_id"])
            return await _at_finalize(app, pos, "EXT_STOP", price)
        _at_save()
    elif pos.get("stop_id") and pos.get("state") == "open":
        act = await broker.stop_active(pos["stop_id"])
        if act is False and price > pos["sl"]:
            pos["stop_miss"] = pos.get("stop_miss", 0) + 1
            if pos["stop_miss"] >= 2:           # дважды подряд - не «моргание» API
                await broker.cancel_stop(pos["stop_id"])
                sid = await broker.place_stop(_at_inst_of(pos), pos["lots_left"], pos["sl"], _at_stop_expire_iso())
                pos["stop_miss"] = 0
                if sid:
                    pos["stop_id"] = sid
                    _at_save()
                else:
                    await _at_exit_all(app, broker, pos, "STOP_LOST", price)
        else:
            pos["stop_miss"] = 0

async def _at_cleanup_stale_stops(app) -> None:
    """Осиротевшие стоп-заявки (снять не удалось при выходе): повторяем снятие, пока не снимется."""
    st = _at_get_state()
    for rec in list(st.setdefault("stale_stops", [])):
        try:
            bk = await at_get_broker(rec["mode"])
            if bk is None:
                continue
            okc = await bk.cancel_stop(rec["stop_id"])
            if okc or (await bk.stop_active(rec["stop_id"])) is False:
                st["stale_stops"].remove(rec)
                _at_save()
                await _at_notify(app, f"✅ {rec['ticker']}: «осиротевший» стоп снят")
        except Exception as e:
            logger.debug(f"stale stop {rec}: {e}")

def _at_cleanup_entering(st: dict) -> int:
    """v51: слот «entering» живёт считанные секунды; если процесс упал/редеплой посреди входа - запись остаётся навсегда и занимает max_positions."""
    now = time.time()
    dead = [k for k, p in st["positions"].items() if p.get("state") == "entering" and now - float(p.get("ts", 0)) > 300]
    for k in dead:
        st["positions"].pop(k, None)
    if dead:
        logger.warning(f"autotrade: удалено осиротевших слотов entering: {len(dead)}")
        _at_save()
    return len(dead)

async def at_manager_loop(app) -> None:
    """Ведёт открытые позиции. Работает и при mode=off: «выключить» = не открывать НОВЫЕ позиции,
    а уже открытые бот доводит до выхода (бросать позицию без присмотра нельзя)."""
    global _at_last_reconcile, _at_state
    while True:
        try:
            _update_heartbeat("autotrade")
            if not _at_is_leader():
                _AT_LEAD["was"] = False
                await asyncio.sleep(AT_POLL_SEC)
                continue
            if _AT_LEAD["was"] is False:
                _at_state = None                      # стали лидером: состояние могло измениться у прежнего лидера - перечитать из Redis
                logger.warning("autotrade: этот экземпляр стал лидером, состояние перечитано")
            _AT_LEAD["was"] = True
            st = _at_get_state()
            _at_roll_day()
            async with _AT_LOCK:
                _at_cleanup_entering(st)
            await _at_cleanup_stale_stops(app)
            active = [p for p in st["positions"].values() if p.get("state") in ("open", "closing", "waiting")]
            if active:
                settings = get_bot_settings()
                now = msk_now()
                do_recon = time.time() - _at_last_reconcile >= AT_RECONCILE_SEC
                if do_recon:
                    _at_last_reconcile = time.time()
                prices = await asyncio.gather(*[fetch_last_price_tinkoff(p["figi"], urgent=True) for p in active])
                for pos, price in zip(active, prices):
                    try:
                        async with _AT_LOCK:
                            if pos["id"] not in st["positions"]:
                                continue
                            broker = await at_get_broker(pos["mode"])
                            if broker is None:
                                logger.warning(f"autotrade: нет брокера для {pos['mode']}, позиция {pos['ticker']} без присмотра!")
                                continue
                            if not price:
                                price = pos.get("last_price") or pos["entry"]
                            else:
                                pos["last_price"] = price
                            if pos["mode"] != "dry" and pos.get("pending_orders"):
                                await _at_settle_pending(app, broker, pos, price)
                                if pos["id"] not in st["positions"]:
                                    continue
                            if pos.get("state") == "waiting":
                                continue
                            if do_recon and pos["mode"] != "dry" and pos.get("state") == "open":
                                await _at_reconcile(app, broker, pos, price)
                                if pos["id"] not in st["positions"]:
                                    continue
                            for act in at_decide(pos, price, now, settings):
                                if pos["id"] not in st["positions"]:
                                    break
                                if act["type"] == "partial":
                                    await _at_partial(app, broker, pos, act, price)
                                else:
                                    await _at_exit_all(app, broker, pos, act["reason"], price)
                                    break
                    except Exception as e:
                        logger.error(f"autotrade manage {pos.get('ticker')}: {e}", exc_info=True)
                await _at_check_daily_loss(app)
        except Exception as e:
            logger.error(f"at_manager_loop: {e}", exc_info=True)
        await asyncio.sleep(AT_POLL_SEC)

async def _at_check_daily_loss(app) -> None:
    st = _at_get_state()
    if st.get("paused"):
        return
    lim = float(get_bot_settings().get("autotrade_daily_loss_pct", 3.0) or 0)
    eq = st.get("day_start_equity") or 0
    if lim <= 0 or eq <= 0:
        return
    unreal = sum((p.get("last_price", p["entry"]) - p["entry"]) * p["lots_left"] * p["lot"]
                 for p in st["positions"].values() if p.get("state") in ("open", "closing"))
    total = st.get("realized_today", 0.0) + unreal
    if total <= -eq * lim / 100:
        st["paused"] = f"дневной лимит убытка {lim:.1f}% ({total:+.0f} ₽)"
        _at_save()
        await _at_notify(app, f"🛑 <b>Автоторговля: новые входы на сегодня остановлены</b>\n"
                              f"Дневной результат {total:+.0f} ₽ достиг лимита −{lim:.1f}% от капитала. "
                              f"Открытые позиции веду до выхода. Завтра лимит сбросится.")

# ───────── ВХОД ─────────
AT_SANDBOX_LEVERAGE = 2.0      # песочница T-Invest: упрощённое плечо 2 в обе стороны для всех бумаг (док. «Песочница»)

def at_size_by_margin_active(mode: str, settings: dict) -> bool:
    """Размер позиции от покупательной способности. В БОЕВОМ режиме - только по явному переключателю (реальные деньги)."""
    if not int(float(settings.get("autotrade_size_by_margin", 1) or 0)):
        return False
    if mode == "live" and not int(float(settings.get("autotrade_live_margin", 0) or 0)):
        return False
    return True

def at_eff_leverage(mode: str, settings: dict) -> float:
    lev = float(settings.get("autotrade_max_leverage", 3.0) or 1.0)
    return min(lev, AT_SANDBOX_LEVERAGE) if mode == "sandbox" else lev

def at_used_rub(st: dict, mode: str) -> float:
    return sum(p["entry"] * p["lots_left"] * p["lot"] for p in st["positions"].values()
               if p.get("mode") == mode and p.get("state") in ("open", "closing", "entering", "waiting"))

def at_margin_budget(mode: str, equity: float, used: float, settings: dict) -> dict:
    """Покупательная способность = капитал × плечо; в работу идёт доля use, поровну между max_positions позиций."""
    lev = at_eff_leverage(mode, settings)
    use = max(0.1, min(1.0, float(settings.get("autotrade_margin_use_pct", 90) or 100) / 100))
    maxpos = max(1, int(float(settings.get("autotrade_max_positions", 5) or 1)))
    total = equity * lev
    cap = total * use
    return {"lev": lev, "total": total, "cap": cap, "use": use, "maxpos": maxpos,
            "per_pos": cap / maxpos, "free": max(0.0, cap - used)}

async def _at_capacity(broker, mode: str, inst: dict, lots: int, price: float, equity: float | None, settings: dict) -> tuple[bool, str, int, dict]:
    """(можно ли, причина отказа, лотов, сведения о марже). Порядок: наш потолок плеча -> расчёт брокера (GetMaxLots, боевой) ->
    запасной вариант по ставкам риска. Если целевой размер не влезает - уменьшаем до того, что влезает (не меньше половины цели)."""
    st = _at_get_state()
    one = inst["lot"] * price
    used = at_used_rub(st, mode)
    maxlev = at_eff_leverage(mode, settings)                 # в песочнице не выше x2 (упрощённое плечо песочницы)
    info: dict = {"source": "нет", "own_lots": None, "margin_lots": None}
    floor_lots = max(1, -(-lots // 2))                      # не меньше половины целевого размера

    def shrink(fit: int, why_zero: str):
        if fit < floor_lots:
            return False, why_zero, 0, info
        return True, "", min(lots, fit), info

    if equity:
        fit = int(max(0.0, equity * maxlev - used) // one)
        if fit < lots:
            ok, why, n, _ = shrink(fit, f"потолок плеча x{maxlev:g}: уже {used:.0f} ₽, ещё доступно {max(0.0, equity * maxlev - used):.0f} ₽ (< {one * floor_lots:.0f} ₽)")
            if not ok:
                return False, why, 0, info
            lots = n
    buf = (equity or 0) * float(settings.get("autotrade_margin_buffer_pct", 5.0) or 0) / 100
    if mode == "live":
        ml = await broker.max_buy_lots(inst, price)
        mar, own = (ml or {}).get("margin"), (ml or {}).get("own")
        if mar is not None:
            info.update(source="GetMaxLots (расчёт брокера)", own_lots=(own or {}).get("lots"), margin_lots=mar["lots"])
            rub = mar["rub"] if mar["rub"] > 0 else mar["lots"] * one
            fit = int(max(0.0, min(mar["lots"] * one, rub) - buf) // one)
            ok, why, n, _ = shrink(fit, f"брокер: с плечом доступно {mar['lots']} лот (≈{mar['lots'] * one:.0f} ₽), "
                                         f"запас {buf:.0f} ₽ - для входа не хватает")
            return (ok, why, n, info) if ok else (False, why, 0, info)
    if mode in ("live", "sandbox"):
        m = await broker.margin()
        if m is not None and mode == "sandbox" and not (m.get("liquid") or 0) > 0:
            m = None                # песочница вернула нули - показатели считаем недоступными (потолок x2 выше всё равно держит)
        if m is None:
            if mode == "live" and equity and used + lots * one > equity:
                return False, "маржинальные показатели недоступны - без плеча лимит = капитал", 0, info
        else:
            rate = max(inst.get("dlong", 0), inst.get("dlong_min", 0)) or 0.5
            info.update(source=f"ставка риска {rate:.0%} (оценка)")
            free = m["liquid"] - m["starting"]
            fit = int(max(0.0, free - buf) // (one * rate))
            ok, why, n, _ = shrink(fit, f"маржа: свободно {free:.0f} ₽, на лот нужно ≈{one * rate:.0f} ₽ (ставка {rate:.0%}) + запас {buf:.0f} ₽")
            return (ok, why, n, info) if ok else (False, why, 0, info)
    return True, "", lots, info

async def autotrade_on_signal(app, s: dict) -> None:
    """Точка входа из _evaluate_and_edit_signal: сигнал v1 уже подтверждён ИИ (CONFIRMED)."""
    mode = at_get_mode()
    if mode == "off":
        return
    if not _at_is_leader(for_entry=True):
        return
    ticker = s.get("ticker", "?")
    try:
        await _at_try_enter(app, s, mode)
    except Exception as e:
        logger.error(f"autotrade entry {ticker}: {e}", exc_info=True)
        await _at_notify(app, f"⚠️ Автоторговля [{AT_MODE_TAG.get(mode)}]: ошибка при входе в {ticker}: {e}")

async def _at_try_enter(app, s: dict, mode: str) -> None:
    ticker = s["ticker"]
    settings = get_bot_settings()
    st = _at_get_state()
    _at_roll_day()

    async def skip(reason: str, notify: bool = False):
        logger.info(f"autotrade skip {ticker}: {reason}")
        fn("at_skip")
        _at_journal("skip", ticker=ticker, reason=reason)
        if notify:
            await _at_notify(app, f"⏭ <b>Автоторговля [{AT_MODE_TAG.get(mode)}]: {ticker} пропущен</b>\n{reason}")

    if "LONG" not in s.get("tech_signal", ""):
        return await skip("только LONG (шорты в автоторговле выключены)")
    now = msk_now()
    ph = get_session_phase()
    if ph.get("phase") not in ("morning", "afternoon", "evening") or now.weekday() >= 5 or not ph.get("enter", True):
        return await skip(f"сессия: {ph.get('label', '')}")
    if ph.get("phase") == "evening" and now.hour * 60 + now.minute >= AT_ENTRY_CUTOFF_EVE[0] * 60 + AT_ENTRY_CUTOFF_EVE[1]:
        return await skip("слишком поздно для нового входа")
    if st.get("paused"):
        return await skip(f"входы остановлены: {st['paused']}")
    if int(s.get("tech_score", 0)) < int(settings.get("autotrade_min_score", 65)):
        return await skip(f"tech_score {s.get('tech_score')} < {settings.get('autotrade_min_score')}")
    if time.time() - st["last_exit"].get(ticker, 0) < AT_COOLDOWN_MIN * 60:
        return await skip(f"пауза {AT_COOLDOWN_MIN} мин после предыдущего выхода по тикеру")
    # kill-switch: если реальные сделки (с комиссией) в среднем убыточны - входы стоп, пока вы сами не пересмотрите настройки
    _ks_n = int(settings.get("autotrade_killswitch_n", 30) or 0)
    if mode != "dry" and _ks_n >= 10:
        _recent = [c for c in st.get("closed", []) if c.get("mode") == mode][-_ks_n:]
        if len(_recent) >= _ks_n:
            _avg = sum(float(c.get("pnl_pct", 0)) for c in _recent) / len(_recent)
            if _avg < float(settings.get("autotrade_killswitch_min_avg_pct", -0.10)):
                _first = st.get("ks_notified_day") != st.get("day")
                st["ks_notified_day"] = st.get("day")
                return await skip(f"kill-switch: средний результат последних {len(_recent)} сделок {_avg:+.2f}% (порог "
                                  f"{settings.get('autotrade_killswitch_min_avg_pct')}%). Входы остановлены до пересмотра настроек.", notify=_first)

    maxpos = int(settings.get("autotrade_max_positions", 5))
    async with _AT_LOCK:
        mine = [p for p in st["positions"].values() if p.get("state") in ("open", "closing", "entering", "waiting")]
        if any(p["ticker"] == ticker for p in mine):
            return await skip("позиция по тикеру уже открыта")
        if len(mine) >= maxpos:
            return await skip(f"занято {len(mine)} из {maxpos} позиций", notify=True)
        _mxs = int(settings.get("autotrade_max_per_sector", 2) or 0)        # v51: 5 лонгов по MOEX - одна ставка на индекс; лимит на сектор
        if _mxs > 0:
            _sec = (MOEX_STOCKS.get(ticker) or ("", "", ""))[2]
            _same = [p for p in mine if (MOEX_STOCKS.get(p["ticker"]) or ("", "", ""))[2] == _sec]
            if _sec and len(_same) >= _mxs:
                return await skip(f"сектор «{_sec}»: уже {len(_same)} из {_mxs} позиций")
        pos_id = f"{ticker}_{int(time.time())}"
        st["positions"][pos_id] = {"id": pos_id, "ticker": ticker, "state": "entering", "mode": mode,
                                   "entry": s["price"], "lots_left": 0, "lot": 1, "ts": time.time()}   # резерв слота

    def release():
        st["positions"].pop(pos_id, None)
        _at_save()

    try:
        broker = await at_get_broker(mode)
        inst = await at_instrument(ticker)
        if broker is None or inst is None:
            release()
            return await skip("нет доступа к счёту/инструменту (см. /autotrade → Проверка)", notify=True)
        if not (inst["buy_ok"] and inst["sell_ok"] and inst["api_ok"]):
            release()
            return await skip("инструмент недоступен для торговли через API", notify=True)

        figi = inst["figi"]
        cur = await fetch_last_price_tinkoff(figi, urgent=True) or s["price"]
        atr = float(s.get("atr_raw") or 0) or cur * 0.004
        lim = float(settings.get("price_drift_max_atr", 0.3) or 0)
        if lim > 0 and (cur - s["price"]) / atr > lim:
            release()
            return await skip(f"цена убежала: {fmt_price(s['price'])} → {fmt_price(cur)}")

        sl_tp = s.get("sl_tp") or {}
        sl, tp1, tp2, tp3 = (float(sl_tp.get(k) or 0) for k in ("sl", "tp1", "tp2", "tp3"))
        if not (0 < sl < cur < tp1):
            release()
            return await skip(f"некорректные уровни: SL {sl}, цена {cur}, TP1 {tp1}")
        _tp1_pct = (tp1 / cur - 1) * 100
        _cost_pct = 2 * float(settings.get("autotrade_fee_pct", 0.05) or 0) + 0.06     # 0.06% - допущение о проскальзывании за круг
        _ratio = float(settings.get("autotrade_min_tp_cost_ratio", 3.0) or 0)
        if _ratio > 0 and _tp1_pct < _ratio * _cost_pct:
            release()
            return await skip(f"TP1 {_tp1_pct:.2f}% < {_ratio:g}× издержек ({_cost_pct:.2f}%)")

        equity = await broker.equity()
        if mode == "live" and not equity:
            release()
            return await skip("не удалось получить размер капитала (fail-safe)", notify=True)
        if st.get("day_start_equity", 0) <= 0 and equity:
            st["day_start_equity"] = equity
        if equity:
            st["last_equity"], st["last_equity_mode"], st["last_equity_ts"] = float(equity), mode, time.time()
        one_lot = inst["lot"] * cur
        if at_size_by_margin_active(mode, settings) and (equity or mode == "dry"):
            # размер от покупательной способности: капитал × плечо × доля / число позиций (дальше - лимит риска и ёмкость)
            eq_m = float(equity or settings.get("autotrade_dry_equity", 10000))
            bud = at_margin_budget(mode, eq_m, at_used_rub(st, mode), settings)
            if one_lot > bud["free"]:
                release()
                return await skip(f"1 лот = {one_lot:.0f} ₽ > свободной покупательной способности {bud['free']:.0f} ₽ "
                                  f"(капитал {eq_m:.0f} ₽ × плечо {bud['lev']:g} × {bud['use']:.0%}, уже занято {at_used_rub(st, mode):.0f} ₽)", notify=True)
            lots = max(1, int(bud["per_pos"] // one_lot))
            lots = max(1, min(lots, int(bud["free"] // one_lot)))
        else:
            # размер: лотов так, чтобы сумма была ближе к целевой, но не больше максимума (фиксированная сумма)
            target = float(settings.get("autotrade_position_rub", 5500))
            maxrub = float(settings.get("autotrade_position_max_rub", 6000))
            lots = max(1, int(round(target / one_lot)))
            while lots > 1 and lots * one_lot > maxrub:
                lots -= 1
            if lots * one_lot > maxrub:
                release()
                return await skip(f"1 лот = {one_lot:.0f} ₽ > лимита позиции {maxrub:.0f} ₽", notify=True)
        risk_lot = inst["lot"] * (cur - sl)
        max_risk = (equity or float(settings.get("autotrade_dry_equity", 10000))) * float(settings.get("autotrade_max_risk_pct", 2.0)) / 100
        if risk_lot > 0 and lots * risk_lot > max_risk:          # v51: размер от риска - уменьшаем лоты под лимит риска, а не просто отказываем
            _lots_r = int(max_risk // risk_lot)
            if _lots_r < 1:
                release()
                return await skip(f"риск 1 лота {risk_lot:.0f} ₽ > лимита {max_risk:.0f} ₽ (стоп слишком далеко)", notify=True)
            lots = min(lots, _lots_r)
        risk_rub = lots * risk_lot

        async with _AT_LOCK:
            ok, why, lots, cap_info = await _at_capacity(broker, mode, inst, lots, cur, equity, settings)
        if not ok:
            release()
            return await skip(why, notify=True)

        limit_px = _at_round_step(cur * (1 + float(settings.get("autotrade_entry_slip_pct", 0.15)) / 100), inst["step"], "ceil")
        baseline = await broker.position_lots(inst)        # сколько этого эмитента уже на счёте (свои/ручные) - чтобы потом отличить «лишнее»
        filled, avg, err, pend = await broker.buy_limit(inst, lots, limit_px, cur)
        if filled <= 0 and not pend:
            release()
            return await skip(f"заявка не исполнилась ({err or 'цена ушла за лимит'}) - отменена", notify=True)
        waiting = filled <= 0

        f1 = float(settings.get("partial_tp1_pct", 50)) / 100
        f2 = float(settings.get("partial_tp2_pct", 25)) / 100
        q1, q2, q3 = at_stage_lots(filled, f1, f2) if filled > 0 else (0, 0, 0)
        pos = {"id": pos_id, "ticker": ticker, "figi": figi, "uid": inst.get("uid", ""), "lot": inst["lot"], "step": inst["step"], "mode": mode,
               "state": "waiting" if waiting else "open", "stage": 0, "lots_total": filled, "lots_left": filled, "q1": q1, "q2": q2, "q3": q3,
               "entry": avg if filled > 0 else cur, "sl": sl, "sl_orig": sl, "tp1": tp1, "tp2": tp2, "tp3": tp3,
               "opened_ts": time.time(), "stop_id": None, "realized_rub": 0.0, "last_price": avg if filled > 0 else cur,
               "baseline_lots": baseline,
               "pending_orders": ([{"id": pend, "seen": filled, "ts": time.time()}] if pend else [])}
        async with _AT_LOCK:
            st["positions"][pos_id] = pos
            if filled > 0:
                st.setdefault("slips", []).append({"day": msk_now().strftime("%Y-%m-%d"),
                                                   "pct": round((avg - s["price"]) / s["price"] * 100, 3)})
                st["slips"] = st["slips"][-60:]
            _at_save()
        fn("at_open")
        if waiting:
            await _at_notify(app, f"⏳ <b>{ticker}</b>: заявка входа не подтверждена как отменённая - слежу за ней. "
                                  f"Если она исполнится позже, возьму лоты под защиту (стоп) автоматически.")
            return

        if avg <= sl:      # проскочили стоп уже на входе
            async with _AT_LOCK:
                await _at_exit_all(app, broker, pos, "SL", avg)
            return
        sid = await broker.place_stop(inst, filled, sl, _at_stop_expire_iso())
        if not sid:
            await _at_notify(app, f"🚨 <b>{ticker}: не удалось выставить стоп-ордер - закрываю позицию</b>")
            async with _AT_LOCK:
                await _at_exit_all(app, broker, pos, "STOP_FAIL", avg)
            return
        pos["stop_id"] = sid
        _at_save()
        _at_journal("open", ticker=ticker, mode=mode, lots=filled, entry=avg, sl=sl, tp1=tp1, tp2=tp2, tp3=tp3)
        rub = filled * inst["lot"] * avg
        mline = ""
        if cap_info.get("own_lots") is not None:
            own_l = min(filled, cap_info["own_lots"])
            mar_l = max(0, filled - own_l)
            pos["margin_lots"] = mar_l
            mline = f"💳 На свои: {own_l} лот, на маржу: {mar_l} лот (≈{mar_l * inst['lot'] * avg:.0f} ₽ заёмных)\n"
        elif mode == "live":
            mline = "💳 Брокер не вернул разбивку «свои/маржа» (GetMaxLots)\n"
        if mode == "live":
            try:
                mm = await broker.margin()
                if mm:
                    mline += f"Свободно маржи после входа ≈{mm['liquid'] - mm['starting']:.0f} ₽, уровень достаточности {mm['level']:.2f}\n"
            except Exception:
                pass
        await _at_notify(app,
            f"🤖 <b>[{AT_MODE_TAG.get(mode)}] Открыт LONG {ticker}</b>\n"
            f"{filled} лот × {inst['lot']} = {rub:.0f} ₽ по {fmt_price(avg)} ₽\n{mline}"
            f"SL {fmt_price(sl)} (риск ≈{filled * inst['lot'] * (avg - sl):.0f} ₽) | TP1 {fmt_price(tp1)} | TP2 {fmt_price(tp2)} | TP3 {fmt_price(tp3)}\n"
            f"Выходы: TP1 {q1} лот, TP2 {q2} лот, остаток {q3} лот.")
    except Exception:
        if st["positions"].get(pos_id, {}).get("state") == "entering":
            release()
        raise

# ───────── ПРОВЕРКА ГОТОВНОСТИ, СТАТУС, КНОПКИ ─────────
async def at_preflight(mode: str) -> tuple[bool, list[str]]:
    lines, ok_all = [], True
    eq_pre = None
    def chk(ok: bool, text: str, hard: bool = True):
        nonlocal ok_all
        lines.append(("✅ " if ok else ("❌ " if hard else "⚠️ ")) + text)
        if not ok and hard:
            ok_all = False
    if mode in ("live", "sandbox"):
        chk(bool(ADMIN_CHAT_ID), "ADMIN_CHAT_ID задан (иначе командой управляет кто угодно)")
        chk(_get_redis() is not None, "Redis подключён (состояние позиций должно переживать перезапуск)")
        token = AT_TOKEN if mode == "live" else AT_SANDBOX_TOKEN
        chk(bool(token), "токен: TINKOFF_TRADE_TOKEN" if mode == "live" else "токен: TINKOFF_SANDBOX_TOKEN")
        if token:
            acc, note = await _at_resolve_account(mode)
            chk(bool(acc), f"счёт: {('…' + acc[-4:] + ', ' + note) if acc else note}")
            if acc:
                ok, d = await _at_call(mode, "UsersService", "GetAccounts", {})
                lvl = next((a.get("accessLevel") for a in d.get("accounts", []) if a["id"] == acc), "")
                chk(lvl in ("ACCOUNT_ACCESS_LEVEL_FULL_ACCESS", ""), f"права токена на счёт: {lvl or 'не указаны'} (нужен полный доступ)")
                b = AtTinkoffBroker(mode, acc)
                eq = await b.equity()
                eq_pre = eq
                chk(bool(eq), f"капитал: {eq:,.0f} ₽".replace(",", " ") if eq else "капитал не получен", hard=(mode == "live"))
                m = await b.margin()
                if m:
                    free = m["liquid"] - m["starting"]
                    chk(True, f"маржа: ликвидный портфель {m['liquid']:.0f} ₽, начальная маржа {m['starting']:.0f} ₽, свободно ≈{free:.0f} ₽")
                    if mode == "sandbox":
                        lines.append("ℹ️ Песочница: маржа и шорты открыты, плечо упрощённо ×2; стоп-заявки поддерживаются; заявки не двигают рынок, "
                                     "поэтому исполнение оптимистичнее реального (нет проскальзывания и нехватки ликвидности)")
                elif mode == "sandbox":
                    lines.append("ℹ️ Песочница: маржа и шорты открыты, плечо упрощённо ×2; стоп-заявки поддерживаются; заявки не двигают рынок, "
                                 "поэтому исполнение оптимистичнее реального. Показатели маржи брокера не получены - потолок плеча ×2 держит бот")
                else:
                    chk(False, "маржинальные показатели недоступны (маржа не подключена?) - плечо будет ограничено капиталом", hard=False)
    else:
        chk(bool(TINKOFF_TOKEN), "обычный токен для котировок (TINKOFF_TOKEN)")
        eq_pre = float(get_bot_settings().get("autotrade_dry_equity", 10000))
    # план размера позиций
    _ps = get_bot_settings()
    if eq_pre and at_size_by_margin_active(mode, _ps):
        _b = at_margin_budget(mode, float(eq_pre), 0.0, _ps)
        lines.append(f"ℹ️ Размер от маржи: капитал {float(eq_pre):.0f} ₽ × плечо {_b['lev']:g} = {_b['total']:.0f} ₽ → в работу {_b['use']:.0%} = "
                     f"{_b['cap']:.0f} ₽ → до {_b['maxpos']} позиций по ≈{_b['per_pos']:.0f} ₽ (дальше режет лимит риска сделки)")
    elif mode == "live" and int(float(_ps.get("autotrade_size_by_margin", 1) or 0)) and not int(float(_ps.get("autotrade_live_margin", 0) or 0)):
        lines.append("ℹ️ Боевой режим: размер позиции пока фиксированный (autotrade_live_margin = 0). Расчёт от маржи включается в /settings отдельно - сначала проверьте его на песочнице")
    # какие ликвидные бумаги вообще влезают в лимит позиции
    try:
        maxrub = float(get_bot_settings().get("autotrade_position_max_rub", 6000))
        if eq_pre and at_size_by_margin_active(mode, _ps):
            maxrub = at_margin_budget(mode, float(eq_pre), 0.0, _ps)["cap"]
        fits, nofit = [], []
        for t in sorted(LIQUID_TICKERS)[:25]:
            inst = await at_instrument(t)
            px = await fetch_last_price_tinkoff(MOEX_STOCKS[t][0]) if inst else None
            if inst and px:
                (fits if inst["lot"] * px <= maxrub else nofit).append(f"{t} ({inst['lot'] * px:.0f}₽)")
        if fits or nofit:
            lines.append(f"ℹ️ Влезают в {maxrub:.0f} ₽ (1 лот): {', '.join(fits) or '—'}")
            if nofit:
                lines.append(f"ℹ️ Не влезают (бот их пропустит): {', '.join(nofit)}")
    except Exception as e:
        logger.debug(f"preflight lots: {e}")
    return ok_all, lines

async def at_margin_preview_text(mode: str) -> str:
    """Песочница / пробный режим: как бот посчитает размеры позиций (только чтение, ордера не отправляются)."""
    settings, st = get_bot_settings(), _at_get_state()
    broker = await at_get_broker(mode)
    eq = await broker.equity() if broker else None
    if not eq:
        return f"🧮 <b>Расчёт размера</b> [{AT_MODE_TAG.get(mode)}]: капитал не получен (проверьте токен и счёт: 🔎 Проверка)."
    bud = at_margin_budget(mode, float(eq), at_used_rub(st, mode), settings)
    active = at_size_by_margin_active(mode, settings)
    L = [f"🧮 <b>Расчёт размера позиций</b> [{AT_MODE_TAG.get(mode)}]",
         f"Капитал {eq:,.0f} ₽ × плечо {bud['lev']:g} = покупательная способность <b>{bud['total']:,.0f} ₽</b>".replace(",", " ")]
    if mode == "sandbox":
        L.append("<i>Песочница T-Invest: упрощённое плечо ×2 для всех бумаг в обе стороны; баланс маржа не увеличивает. "
                 "Реальные ставки риска вашего счёта проверяются только на боевом.</i>")
    L.append(f"В работу {bud['use']:.0%} = {bud['cap']:,.0f} ₽, поровну на {bud['maxpos']} позиций ≈ <b>{bud['per_pos']:,.0f} ₽</b> каждая; "
             f"занято {at_used_rub(st, mode):,.0f} ₽, свободно {bud['free']:,.0f} ₽".replace(",", " "))
    L.append("Размер от маржи: " + ("<b>ВКЛ</b>" if active else f"выкл - фиксированная сумма ≈{settings.get('autotrade_position_rub', 5500):.0f} ₽ (/settings: autotrade_size_by_margin)"))
    max_risk = float(eq) * float(settings.get("autotrade_max_risk_pct", 2.0)) / 100
    L.append(f"Лимит риска сделки: {settings.get('autotrade_max_risk_pct', 2.0):g}% капитала ≈ {max_risk:.0f} ₽ до стопа - может уменьшить размер.")
    shown = 0
    for t in sorted(LIQUID_TICKERS):
        if shown >= 6:
            break
        inst = await at_instrument(t)
        px = await fetch_last_price_tinkoff(MOEX_STOCKS[t][0]) if inst else None
        if not inst or not px:
            continue
        one = inst["lot"] * px
        n = int(bud["per_pos"] // one)
        L.append(f"• {t}: {one:,.0f} ₽/лот → ".replace(",", " ") + (f"{n} лот ≈ {n * one:,.0f} ₽".replace(",", " ") if n >= 1 else
                 ("1 лот (дороже доли на позицию, но влезает)" if one <= bud["free"] else "не влезает")))
        shown += 1
    return "\n".join(L)[:3900]

async def _at_refresh_equity() -> None:
    """Обновляет кэш капитала для статуса (по запросу пользователя)."""
    try:
        mode = at_get_mode()
        if mode == "off":
            return
        b = await at_get_broker(mode)
        eq = await b.equity() if b else None
        if eq:
            st = _at_get_state()
            st["last_equity"], st["last_equity_mode"], st["last_equity_ts"] = float(eq), mode, time.time()
    except Exception as e:
        logger.debug(f"_at_refresh_equity: {e}")

async def at_margin_probe_text() -> str:
    """Только чтение: что брокер разрешит купить прямо сейчас на свои и с плечом. Ордера НЕ отправляются."""
    acc, note = await _at_resolve_account("live")
    if not acc:
        return f"🧮 <b>Тест маржи недоступен:</b> {note}\nНужны токен с доступом к счёту и (если счетов несколько) TINKOFF_ACCOUNT_ID."
    b = AtTinkoffBroker("live", acc)
    settings = get_bot_settings()
    target, maxrub = float(settings.get("autotrade_position_rub", 5500)), float(settings.get("autotrade_position_max_rub", 6000))
    eq, m = await b.equity(), await b.margin()
    L = ["🧮 <b>Тест маржи</b> (расчёт брокера, ордера не отправляются)"]
    L.append(f"Капитал: {eq:,.0f} ₽".replace(",", " ") if eq else "Капитал: не получен")
    if m:
        L.append(f"Ликвидный портфель {m['liquid']:.0f} ₽, начальная маржа {m['starting']:.0f} ₽, свободно ≈{m['liquid'] - m['starting']:.0f} ₽, "
                 f"уровень достаточности {m['level']:.2f}")
    else:
        L.append("⚠️ GetMarginAttributes не ответил: маржа на счёте не подключена или токен без нужных прав.")
    shown, best = 0, 0.0
    for t in sorted(LIQUID_TICKERS):
        if shown >= 6:
            break
        inst = await at_instrument(t)
        px = await fetch_last_price_tinkoff(MOEX_STOCKS[t][0]) if inst else None
        if not inst or not px or inst["lot"] * px > maxrub:
            continue
        one = inst["lot"] * px
        ml = await b.max_buy_lots(inst, px)
        if not ml or not ml.get("margin"):
            L.append(f"• {t} ({one:.0f} ₽/лот): брокер не вернул лимиты")
            shown += 1
            continue
        own, mar = ml.get("own") or {"lots": 0}, ml["margin"]
        L.append(f"• {t} ({one:.0f} ₽/лот): на свои {own['lots']} лот (≈{own['lots'] * one:.0f} ₽), с плечом {mar['lots']} лот (≈{mar['lots'] * one:.0f} ₽)")
        best = max(best, mar["lots"] * one)
        shown += 1
    if best:
        L.append(f"\n→ С плечом сейчас доступно ≈{best:.0f} ₽ на бумагу. Позиций по {target:.0f} ₽: ≈{int(best // target)} "
                 f"(лимит бота {int(settings.get('autotrade_max_positions', 5))}). Это оценка: покупательная способность общая, а не по каждой бумаге отдельно.")
    elif shown == 0:
        L.append("Не нашёл подходящих бумаг (лот дороже лимита позиции).")
    return "\n".join(L)[:3900]

def at_status_text() -> str:
    st, settings = _at_get_state(), get_bot_settings()
    mode = at_get_mode()
    act = [p for p in st["positions"].values() if p.get("state") in ("open", "closing", "entering", "waiting")]
    lines = [f"🤖 <b>Автоторговля v1: {AT_MODE_TAG.get(mode)}</b>"]
    if mode == "off":
        lines.append("<i>Новые входы выключены.</i>")
    eq = st.get("last_equity") if st.get("last_equity_mode") == mode else None
    if eq:
        used = at_used_rub(st, mode)
        bud = at_margin_budget(mode, float(eq), used, settings)
        d0 = float(st.get("day_start_equity", 0) or 0)
        lines.append(f"💼 Капитал: <b>{eq:,.0f} ₽</b>".replace(",", " ") + (f" ({eq - d0:+.0f} ₽ за день)" if d0 > 0 else ""))
        lines.append(f"Покупательная способность ×{bud['lev']:g}: {bud['total']:,.0f} ₽, занято {used:,.0f} ₽ ({used / bud['total']:.0%}), "
                     f"свободно в работу {bud['free']:,.0f} ₽".replace(",", " ") if bud["total"] else "")
    if at_size_by_margin_active(mode, settings):
        _b = at_margin_budget(mode, float(eq or settings.get("autotrade_dry_equity", 10000)), 0.0, settings)
        lines.append(f"Позиций: {len(act)} из {int(settings['autotrade_max_positions'])} | размер от маржи ≈{_b['per_pos']:.0f} ₽ на позицию (плечо ×{_b['lev']:g})")
    else:
        lines.append(f"Позиций: {len(act)} из {int(settings['autotrade_max_positions'])} | "
                     f"≈{settings['autotrade_position_rub']:.0f} ₽ на позицию (макс {settings['autotrade_position_max_rub']:.0f} ₽)")
    if mode == "sandbox":
        lines.append("<i>🏖 Песочница: плечо ×2, заявки не двигают рынок - результат оптимистичнее реального.</i>")
    lines.append(f"Результат за сегодня: <b>{st.get('realized_today', 0):+.0f} ₽</b>" + (f"\n🛑 {st['paused']}" if st.get("paused") else ""))
    for p in act:
        if p.get("state") == "entering":
            lines.append(f"• {p['ticker']} - вход...")
            continue
        if p.get("state") == "waiting":
            lines.append(f"• {p['ticker']} - ждёт исполнения заявки входа")
            continue
        un = (p.get("last_price", p["entry"]) - p["entry"]) * p["lots_left"] * p["lot"]
        lines.append(f"• {p['ticker']} [{p['mode']}] {p['lots_left']}/{p['lots_total']} лот, вход {fmt_price(p['entry'])}, "
                     f"SL {fmt_price(p['sl'])}, сейчас {un:+.0f} ₽" + (f" ⚠️ на счёте +{p['excess_alerted']} лот вне защиты" if p.get("excess_alerted") else ""))
    if st["closed"]:
        lines.append("\nПоследние закрытые:")
        for c in st["closed"][-5:][::-1]:
            lines.append(f"• {c['ticker']} {c['pnl_rub']:+.0f} ₽ ({c['pnl_pct']:+.2f}%) - {c['reason']} [{c['mode']}]")
    return "\n".join(lines)

def _at_menu_kb(mode: str):
    rows = []
    if mode == "off":
        rows.append([InlineKeyboardButton("🧪 Включить ПРОБНЫЙ (без денег)", callback_data="at:dry")])
        rows.append([InlineKeyboardButton("🏖 Песочница", callback_data="at:sandbox"),
                     InlineKeyboardButton("💰 Боевой", callback_data="at:live")])
    else:
        rows.append([InlineKeyboardButton("⏸ ВЫКЛЮЧИТЬ (новые входы)", callback_data="at:off")])
        if mode != "live":
            rows.append([InlineKeyboardButton("💰 Перейти на боевой", callback_data="at:live")])
    rows.append([InlineKeyboardButton("📊 Статус", callback_data="at:status"),
                 InlineKeyboardButton("🔎 Проверка", callback_data="at:check")])
    rows.append([InlineKeyboardButton("🧮 Тест маржи (без ордеров)", callback_data="at:margin")])
    rows.append([InlineKeyboardButton("🛑 Закрыть всё и выключить", callback_data="at:panic")])
    return InlineKeyboardMarkup(rows)

async def at_panic(app, reason: str = "PANIC") -> int:
    at_set_mode("off")
    n = 0
    st = _at_get_state()
    for pos in [p for p in st["positions"].values() if p.get("pending_orders")]:       # висящие заявки входа - снимаем первыми
        bk = await at_get_broker(pos["mode"])
        for po in pos["pending_orders"]:
            if bk is not None:
                await bk.cancel_order(po["id"])
        if pos.get("state") == "waiting":
            st["positions"].pop(pos["id"], None)
    for pos in [p for p in st["positions"].values() if p.get("state") in ("open", "closing")]:
        async with _AT_LOCK:
            broker = await at_get_broker(pos["mode"])
            if broker is None:
                continue
            price = (await fetch_last_price_tinkoff(pos["figi"])) or pos.get("last_price") or pos["entry"]
            await _at_exit_all(app, broker, pos, reason, price)
            n += 1
    return n

@admin_only
async def cmd_autotrade(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await _at_refresh_equity()
    await update.message.reply_text(at_status_text(), parse_mode="HTML", reply_markup=_at_menu_kb(at_get_mode()))

@admin_only
async def cmd_panic(update: Update, context: ContextTypes.DEFAULT_TYPE):
    n = await at_panic(context.application)
    await update.message.reply_text(f"🛑 Автоторговля выключена, закрываю позиций: {n}. Проверь счёт в приложении.")

async def autotrade_callback(update: Update, context: ContextTypes.DEFAULT_TYPE):
    q = update.callback_query
    if not ADMIN_CHAT_ID or str(q.message.chat_id) != ADMIN_CHAT_ID:
        await q.answer("Только для администратора (задай ADMIN_CHAT_ID)", show_alert=True)
        return
    await q.answer()
    data = q.data.split(":", 1)[1]
    app = context.application

    async def show(text: str, kb=None):
        try:
            await q.edit_message_text(text, parse_mode="HTML", reply_markup=kb or _at_menu_kb(at_get_mode()))
        except Exception:
            pass

    if data == "menu" or data == "status":
        await _at_refresh_equity()
        return await show(at_status_text())
    if data == "off":
        at_set_mode("off")
        return await show("⏸ <b>Автоторговля выключена.</b> Новых входов не будет; уже открытые позиции бот доведёт до выхода "
                          "(чтобы закрыть их сразу - кнопка 🛑).\n\n" + at_status_text())
    if data == "dry":
        at_set_mode("dry")
        return await show("🧪 <b>Пробный режим включён.</b> Бот ведёт виртуальные позиции по сигналам v1 - ордера НЕ отправляются.\n\n" + at_status_text())
    if data == "sandbox":
        ok, lines = await at_preflight("sandbox")
        if not ok:
            return await show("🏖 <b>Песочница не готова</b>\n" + "\n".join(lines))
        at_set_mode("sandbox")
        return await show("🏖 <b>Режим песочницы включён.</b>\n" + "\n".join(lines) + "\n\n" + at_status_text())
    if data == "margin":
        if at_get_mode() in ("sandbox", "dry"):
            return await show(await at_margin_preview_text(at_get_mode()))
        return await show(await at_margin_probe_text())
    if data == "check":
        ok, lines = await at_preflight("live")
        return await show(("✅ <b>Готов к боевому режиму</b>" if ok else "❌ <b>К боевому режиму не готов</b>") + "\n" + "\n".join(lines))
    if data == "live":
        ok, lines = await at_preflight("live")
        head = ("⚠️ <b>Боевой режим: реальные деньги, маржа, плечо.</b>\n"
                "Бот будет САМ открывать до "
                f"{int(get_bot_settings()['autotrade_max_positions'])} позиций по ≈{get_bot_settings()['autotrade_position_rub']:.0f} ₽ "
                "и закрывать их. Убытки реальные и усиливаются плечом.\n"
                "Рекомендация: сначала 1-2 недели 🧪 пробного режима.\n\n")
        kb = InlineKeyboardMarkup(([[InlineKeyboardButton("✅ Да, включить боевой", callback_data="at:live_ok")]] if ok else [])
                                  + [[InlineKeyboardButton("↩️ Отмена", callback_data="at:menu")]])
        return await show(head + "\n".join(lines) + ("" if ok else "\n\n<b>Исправь ❌ - и повтори.</b>"), kb)
    if data == "live_ok":
        ok, lines = await at_preflight("live")
        if not ok:
            return await show("❌ <b>Боевой режим не включён</b>\n" + "\n".join(lines))
        at_set_mode("live")
        _at_get_state()["paused"] = ""
        _at_save()
        return await show("💰 <b>БОЕВОЙ режим включён.</b>\n\n" + at_status_text())
    if data == "panic":
        kb = InlineKeyboardMarkup([[InlineKeyboardButton("🛑 Да, закрыть всё", callback_data="at:panic_ok")],
                                   [InlineKeyboardButton("↩️ Отмена", callback_data="at:menu")]])
        return await show("🛑 Выключить автоторговлю и закрыть <b>все</b> позиции бота по рынку?", kb)
    if data == "panic_ok":
        n = await at_panic(app)
        return await show(f"🛑 Автоторговля выключена. Закрываю позиций: {n}. Сверься со счётом в приложении.\n\n" + at_status_text())


# ═══════════════════════════════════════════════════════════════════════════
# v37: ИНТРАДЕЙ ПОД РЫНОК РФ - катализаторы, RVOL по времени суток, жизнеспособность,
# драйверы (Brent / USD-RUB / индекс / золото), «новость уже в цене», воронка отсечений,
# ежедневный отчёт и сторож данных.
#
# Принцип: рынок РФ новостной, без драйвера в основном стоит. Поэтому технический сигнал
# принимается только при катализаторе (score >= min_catalyst_score). Нет драйвера - нет сделки.
# ═══════════════════════════════════════════════════════════════════════════
import re as _re

MSK_TZ = timezone(timedelta(hours=3))

# ───────── воронка отсечений (для отчёта: какой фильтр что режет) ─────────
_funnel: dict = {}
_funnel_day: str = ""

def fn(key: str, n: int = 1) -> None:
    global _funnel_day
    today = msk_now().strftime("%Y-%m-%d")
    if _funnel_day != today:
        _funnel.clear()
        _funnel_day = today
    _funnel[key] = _funnel.get(key, 0) + n
    _sh_funnel("v1", key, n)

def _funnel_from_result(r: dict) -> None:
    fn("scanned")
    gs = r.get("gates_summary") or {}
    if not gs:
        return
    fn("direction")
    sig = r.get("tech_signal", "")
    if "LONG" in sig or "SHORT" in sig:
        fn("signal_tech")
        return
    cr = r.get("cut_reason")
    if cr:
        fn("cut_" + cr)
        return
    for key, name in (("gate_trend", "trend"), ("gate_vol", "volume"), ("gate_exec", "exec"), ("gate_fresh", "fresh")):
        if gs.get(key) is False:
            fn("cut_" + name)
            break

FUNNEL_NAMES = {"trend": "слабый тренд", "volume": "мало объёма (RVOL)", "exec": "свеча у экстремума",
                "fresh": "цена растянута", "no_driver": "нет драйвера", "veto": "драйвер/новость против",
                "priced_in": "новость уже в цене", "viability": "мало хода до TP1",
                "chase": "цена убежала до отправки", "broken": "сетап сломан до отправки"}

# ───────── RVOL по времени суток ─────────
_rvol_prof: dict = {}
_rvol_building: set = set()

def _bucket_key(ts) -> str:
    t = pd.Timestamp(ts)
    if t.tzinfo is None:
        t = t.tz_localize("UTC")
    t = t.tz_convert("Europe/Moscow")
    return f"{t.hour:02d}:{t.minute:02d}"

def rvol_from_profile(prof: dict, df_closed: pd.DataFrame) -> dict | None:
    """RVOL = объём свечи / медианный объём свечи ЭТОГО ЖЕ времени суток за последние дни.
    bar - последняя закрытая свеча, hour - последние 4 свечи (устойчивее к одиночным всплескам)."""
    try:
        last = df_closed.iloc[-1]
        med = prof.get(_bucket_key(last["timestamp"]))
        if not med or med <= 0:
            return None
        bar = float(last["volume"]) / med
        tail = df_closed.tail(4)
        exp = [prof.get(_bucket_key(t)) for t in tail["timestamp"]]
        hour = bar
        if all(exp):
            hour = float(tail["volume"].sum()) / float(sum(exp))
        return {"bar": bar, "hour": hour, "eff": max(bar, hour)}
    except Exception:
        return None

async def _build_rvol_profile(figi: str) -> dict | None:
    today = msk_now().date()
    days, d = [], today - timedelta(days=1)
    while len(days) < 10 and (today - d).days <= 20:
        if d.weekday() < 5:
            days.append(d)
        d -= timedelta(days=1)

    async def one(day):
        s = datetime(day.year, day.month, day.day, 6, 0, tzinfo=MSK_TZ).astimezone(timezone.utc).replace(tzinfo=None)
        e = datetime(day.year, day.month, day.day, 23, 59, tzinfo=MSK_TZ).astimezone(timezone.utc).replace(tzinfo=None)
        return await fetch_candles_tinkoff(figi, "CANDLE_INTERVAL_15_MIN", 200, dt_from_arg=s, dt_to_arg=e)

    frames = []
    for i in range(0, len(days), 3):
        frames += await asyncio.gather(*[one(x) for x in days[i:i + 3]], return_exceptions=True)
        await asyncio.sleep(0.5)
    buckets, n_days = {}, 0
    for df in frames:
        if isinstance(df, Exception) or df is None or len(df) < 8:
            continue
        n_days += 1
        for ts, vol in zip(df["timestamp"], df["volume"]):
            buckets.setdefault(_bucket_key(ts), []).append(float(vol))
    prof = {k: float(np.median(v)) for k, v in buckets.items() if len(v) >= 4}
    if n_days < 5 or not prof:
        return None
    return {"day": today.isoformat(), "prof": prof, "n_days": n_days}

async def ensure_rvol_profile(ticker: str) -> None:
    info = MOEX_STOCKS.get(ticker)
    if not info or ticker in _rvol_building:
        return
    _rvol_building.add(ticker)
    try:
        p = await _build_rvol_profile(info[0])
        today = msk_now().date().isoformat()
        if p:
            _rvol_prof[ticker] = p
            _rset(f"moex:rvol:{ticker}", json.dumps(p))
        else:
            _rvol_prof[ticker] = {"day": today, "prof": None, "retry": time.time() + 3600}
    except Exception as e:
        logger.debug(f"rvol profile {ticker}: {e}")
    finally:
        _rvol_building.discard(ticker)

def rvol_for(ticker: str, df_closed: pd.DataFrame) -> dict | None:
    """Без блокировки скана: нет профиля -> ставим фоновую сборку и в этот раз идём по старому гейту."""
    today = msk_now().date().isoformat()
    prof = _rvol_prof.get(ticker)
    if prof is None:
        raw = _rget(f"moex:rvol:{ticker}")
        if raw:
            try:
                prof = json.loads(raw)
                _rvol_prof[ticker] = prof
            except Exception:
                prof = None
    if not prof or prof.get("day") != today:
        if ticker not in _rvol_building:
            asyncio.create_task(ensure_rvol_profile(ticker))
        return None
    if not prof.get("prof"):
        if time.time() > prof.get("retry", 0) and ticker not in _rvol_building:
            asyncio.create_task(ensure_rvol_profile(ticker))
        return None
    return rvol_from_profile(prof["prof"], df_closed)

async def rvol_warmup_loop(app) -> None:
    """Собирает профили объёма по времени суток для ватчлиста (ликвидные - первыми), раз в день."""
    while True:
        try:
            _update_heartbeat("rvol_warmup")
            today = msk_now().date().isoformat()
            wl = [t for t in load_watchlist() if t in MOEX_STOCKS]
            wl.sort(key=lambda t: 0 if t in LIQUID_TICKERS else 1)
            for t in wl:
                p = _rvol_prof.get(t)
                if p and p.get("day") == today and (p.get("prof") or time.time() < p.get("retry", 0)):
                    continue
                if _rget(f"moex:rvol:{t}"):
                    try:
                        j = json.loads(_rget(f"moex:rvol:{t}"))
                        if j.get("day") == today:
                            _rvol_prof[t] = j
                            continue
                    except Exception:
                        pass
                await ensure_rvol_profile(t)
                await asyncio.sleep(1.0)
        except Exception as e:
            logger.warning(f"rvol_warmup_loop: {e}")
        await asyncio.sleep(900)

# ───────── жизнеспособность: хватит ли ходу до TP1 ─────────
def viability_check(tech_signal: str, price: float, atr: float, sl_tp: dict, df_daily, st: dict) -> tuple[bool, list]:
    why = []
    try:
        if price <= 0:
            return True, []
        min_atr = float(st.get("min_atr_pct", 0.30) or 0)
        if min_atr > 0 and atr / price * 100 < min_atr:
            why.append(f"ATR {atr / price * 100:.2f}% < {min_atr:.2f}% - тихая бумага")
        tp1 = float((sl_tp or {}).get("tp1") or 0)
        tp1_pct = abs(tp1 - price) / price * 100 if tp1 else 0
        min_tp1 = float(st.get("min_tp1_pct", 0.5) or 0)
        if min_tp1 > 0 and tp1 and tp1_pct < min_tp1:
            why.append(f"до TP1 всего {tp1_pct:.2f}% (< {min_tp1:.2f}%)")
        mult = float(st.get("viab_range_mult", 1.5) or 0)
        if mult > 0 and tp1 and isinstance(df_daily, pd.DataFrame) and len(df_daily) >= 6:
            prev = df_daily.iloc[:-1].tail(14)
            avg_rng = float(((prev["high"] - prev["low"]) / prev["close"]).mean() * 100)
            today = df_daily.iloc[-1]
            is_long = "LONG" in tech_signal
            run = ((price - float(today["low"])) if is_long else (float(today["high"]) - price)) / price * 100
            remaining = avg_rng - max(0.0, run)
            if remaining < mult * tp1_pct:
                why.append(f"остаток хода дня ≈{max(remaining, 0):.2f}% < {mult:g}×{tp1_pct:.2f}% до TP1")
    except Exception as e:
        logger.debug(f"viability_check: {e}")
    return (not why), why

# ───────── драйверы: Brent / USD-RUB / индекс / золото ─────────
# (код фьючерса, название, порог движения за час, %). Контракты подбираются АВТОМАТИЧЕСКИ:
# словарь FUTURES вручную ведётся по кварталам и уже истёк (U6 = сентябрь 2026).
DRIVER_ASSETS = {"BR": ("Brent", 0.6), "Si": ("USD/RUB", 0.35), "MX": ("индекс MOEX (фьюч.)", 0.4), "GD": ("золото", 0.4)}
SECTOR_DRIVERS = {"нефтегаз": [("BR", 1)], "золото": [("GD", 1)], "горнодобыча": [("GD", 1)],
                  "металлы": [("Si", 1)], "уголь": [("Si", 1)], "химия": [("Si", 1)]}
_driver_contracts: dict = {"ts": 0.0, "map": {}}
_driver_state: dict = {}

async def update_driver_contracts() -> None:
    if _driver_contracts["map"] and time.time() - _driver_contracts["ts"] < 6 * 3600:
        return
    ok, d = await _at_call("read", "InstrumentsService", "Futures", {"instrumentStatus": "INSTRUMENT_STATUS_BASE"})
    if not ok:
        logger.warning(f"driver contracts: {d.get('message')}")
        return
    now = datetime.now(timezone.utc)
    best: dict = {}
    for i in d.get("instruments", []) or []:
        tk = i.get("ticker", "")
        for asset in DRIVER_ASSETS:
            if not _re.fullmatch(asset + r"[FGHJKMNQUVXZ]\d", tk):
                continue
            try:
                exp = datetime.fromisoformat(str(i.get("expirationDate", "")).replace("Z", "+00:00"))
            except Exception:
                continue
            if (exp - now).days < 5:      # перед экспирацией ликвидность уходит в следующий контракт
                continue
            if asset not in best or exp < best[asset]["exp"]:
                best[asset] = {"figi": i.get("figi") or i.get("uid"), "ticker": tk, "exp": exp}
    if best:
        _driver_contracts["map"], _driver_contracts["ts"] = best, time.time()
        logger.info("driver contracts: " + ", ".join(f"{a}→{c['ticker']}" for a, c in best.items()))

async def update_drivers() -> None:
    for asset, c in list(_driver_contracts["map"].items()):
        try:
            df = await fetch_candles_tinkoff(c["figi"], "CANDLE_INTERVAL_15_MIN", 12, ttl=60)
            if df is None or len(df) < 6:
                continue
            chg = (float(df["close"].iloc[-1]) / float(df["close"].iloc[-5]) - 1) * 100
            _driver_state[asset] = {"chg1h": chg, "ts": time.time()}
        except Exception as e:
            logger.debug(f"driver {asset}: {e}")

def driver_eval(ticker: str, sector: str, direction: str, st: dict | None = None) -> dict:
    """score: вклад в катализатор; veto: причина запрета; opposing: текст, если драйвер против."""
    out = {"score": 0, "veto": None, "opposing": "", "parts": []}
    st = st or get_bot_settings()
    mode = int(st.get("driver_mode", 1) or 0)
    if mode <= 0:
        return out
    sgn = 1.0 if direction == "long" else -1.0
    for asset, sign in SECTOR_DRIVERS.get(sector, []):
        s = _driver_state.get(asset)
        if not s or time.time() - s["ts"] > 600:
            continue
        name, thr = DRIVER_ASSETS[asset]
        move = s["chg1h"] * sign * sgn
        if move >= thr:
            out["score"] += 20; out["parts"].append(f"{name} {s['chg1h']:+.1f}%/ч")
        elif move >= thr / 2:
            out["score"] += 8; out["parts"].append(f"{name} {s['chg1h']:+.1f}%/ч (слабо)")
        elif move <= -thr:
            out["opposing"] = f"{name} {s['chg1h']:+.1f}% за час - против сделки"
            if mode >= 1:
                out["veto"] = out["opposing"]
        elif move <= -thr / 2:
            out["score"] -= 10
            out["opposing"] = f"{name} {s['chg1h']:+.1f}% за час - слабо против"
    s = _driver_state.get("MX")           # тон рынка: бонус/штраф, без запрета
    if s and time.time() - s["ts"] <= 600:
        mv = s["chg1h"] * sgn
        if mv >= DRIVER_ASSETS["MX"][1]:
            out["score"] += 8; out["parts"].append(f"рынок {s['chg1h']:+.1f}%/ч")
        elif mv <= -0.5:
            out["score"] -= 10
    return out

async def check_commodity_driver_alignment(ticker: str, tech_signal: str) -> tuple[bool, str]:
    """Раньше всегда возвращала «конфликта нет»: FIGI-заглушки 'FUT…' считались невалидными, а контракты
    истекли. Теперь - по автоподобранным контрактам; сильное «против» режется ещё до сигнала."""
    tk = normalize_ticker(ticker)
    sector = MOEX_STOCKS.get(tk, ("", "", ""))[2]
    direction = "long" if "LONG" in tech_signal else ("short" if ("SHORT" in tech_signal or "ВЫХОД" in tech_signal) else None)
    if not direction:
        return False, ""
    ev = driver_eval(tk, sector, direction)
    return (True, ev["opposing"]) if ev["opposing"] else (False, "")

# ───────── новости как катализатор (радар) ─────────
_catalyst_news: dict = {}

async def update_catalyst_news() -> None:
    wl = [t for t in load_watchlist() if t in MOEX_STOCKS]
    sem = asyncio.Semaphore(6)

    async def one(t: str):
        async with sem:
            sector = MOEX_STOCKS[t][2]
            try:
                items = await fetch_russian_news(t, sector)
                try:
                    items = items + _load_ticker_facts(t)
                except Exception:
                    pass
            except Exception:
                return
            now = time.time()
            strong = [it for it in items if it.get("is_fact") and not it.get("is_opinion") and it.get("is_specific")
                      and not it.get("unconfirmed") and it.get("certainty", "fact") == "fact" and it.get("stage") != "plan"
                      and (it.get("source") == "sustained_fact" or it.get("age_min", 999) <= 120)
                      and abs(it.get("weight", 0)) >= 4]
            if not strong:
                _catalyst_news.pop(t, None)
                return
            best = max(strong, key=lambda x: abs(x.get("weight", 0)))
            sust = best.get("source") == "sustained_fact"
            prev = _catalyst_news.get(t)
            title = (best.get("title") or "")[:80]
            pub = prev["pub_ts"] if prev and prev.get("title") == title else now - float(best.get("age_min", 0)) * 60
            _catalyst_news[t] = {"weight": int(best.get("weight", 0)), "title": title, "pub_ts": pub, "sustained": sust}
    try:
        await asyncio.wait_for(asyncio.gather(*[one(t) for t in wl], return_exceptions=True), timeout=90)
    except asyncio.TimeoutError:
        logger.warning("update_catalyst_news: таймаут")

def _gap_info(df_closed: pd.DataFrame, df_daily) -> dict | None:
    try:
        ts = pd.to_datetime(df_closed["timestamp"], utc=True).dt.tz_convert("Europe/Moscow")
        today = msk_now().date()
        mask = (ts.dt.date == today).values
        if not mask.any() or mask.all():
            return None
        i = int(np.argmax(mask))
        prev_close = float(df_closed["close"].iloc[i - 1])
        open_today = float(df_closed["open"].iloc[i])
        if prev_close <= 0 or not isinstance(df_daily, pd.DataFrame) or len(df_daily) < 6:
            return None
        prev = df_daily.iloc[:-1].tail(14)
        avg_rng = float(((prev["high"] - prev["low"]) / prev["close"]).mean() * 100)
        gap = (open_today - prev_close) / prev_close * 100
        return {"gap_pct": gap, "ratio": abs(gap) / avg_rng if avg_rng > 0 else 0, "prev_close": prev_close, "open": open_today}
    except Exception:
        return None

def evaluate_catalyst(ticker: str, sector: str, direction: str, price: float, atr: float,
                      df_closed: pd.DataFrame, df_daily, rvol: dict | None, imoex_regime: dict | None,
                      st: dict | None = None) -> dict:
    """Оценка «есть ли причина для движения» (0-100). Новость + RVOL по времени суток + гэп + драйвер.
    Новость, которую цена уже отыграла (> priced_in_max_atr ATR с момента публикации), в зачёт не идёт."""
    st = st or get_bot_settings()
    sgn = 1 if direction == "long" else -1
    cat = {"score": 0, "veto": None, "priced_in": False, "parts": {}, "notes": []}

    # 1) новость
    n = _catalyst_news.get(ticker)
    if n:
        w = n["weight"]
        age_min = (time.time() - n["pub_ts"]) / 60
        base = min(50.0, abs(w) * 5.0)
        if n.get("sustained"):
            base = min(25.0, base * 0.5)
        elif age_min > 30:
            base *= max(0.5, 1 - (age_min - 30) / 180)
        priced = False
        if not n.get("sustained") and atr > 0:
            try:
                ts = pd.to_datetime(df_closed["timestamp"], utc=True)
                pub = pd.Timestamp(n["pub_ts"], unit="s", tz="UTC")
                idx = int(ts.searchsorted(pub))
                idx = min(max(idx - 1, 0), len(df_closed) - 1)
                price_then = float(df_closed["open"].iloc[idx])
                moved = (1 if w > 0 else -1) * (price - price_then) / atr
                if moved > float(st.get("priced_in_max_atr", 1.2) or 99):
                    priced = True
                    cat["notes"].append(f"новость уже в цене (+{moved:.1f} ATR)")
            except Exception:
                pass
        if priced:
            cat["priced_in"] = True
        elif (1 if w > 0 else -1) == sgn:
            cat["parts"]["news"] = round(base)
            cat["notes"].append(f"новость {w:+d}/10, {age_min:.0f} мин")
        elif abs(w) >= 6 and age_min <= 60 and not n.get("sustained"):
            cat["veto"] = f"свежая новость {w:+d}/10 против сделки"

    # 2) RVOL по времени суток
    if rvol:
        e = rvol["eff"]
        pts = 25 if e >= 3 else (15 if e >= 2 else 0)
        if pts:
            cat["parts"]["rvol"] = pts
            cat["notes"].append(f"RVOL x{e:.1f}")

    # 3) гэп (если ещё держится)
    g = _gap_info(df_closed, df_daily)
    if g and (1 if g["gap_pct"] > 0 else -1) == sgn and g["ratio"] >= 0.5:
        held = (price >= g["prev_close"] + 0.5 * (g["open"] - g["prev_close"])) if g["gap_pct"] > 0 \
            else (price <= g["prev_close"] + 0.5 * (g["open"] - g["prev_close"]))
        if held:
            cat["parts"]["gap"] = 25 if g["ratio"] >= 1.0 else 15
            cat["notes"].append(f"гэп {g['gap_pct']:+.1f}%")

    # 4) драйверы
    dv = driver_eval(ticker, sector, direction, st)
    if dv["score"]:
        cat["parts"]["driver"] = dv["score"]
    cat["notes"] += dv["parts"]
    if dv["veto"] and not cat["veto"]:
        cat["veto"] = dv["veto"]

    # 5) режим IMOEX
    reg = (imoex_regime or {}).get("regime")
    if reg == "bull":
        cat["parts"]["market"] = 5 * sgn
    elif reg == "bear":
        cat["parts"]["market"] = -5 * sgn
    cat["score"] = int(max(0, min(100, sum(cat["parts"].values()))))
    return cat

def catalyst_gate(cat: dict, st: dict | None = None) -> tuple[bool, str, str]:
    """(пропускаем?, причина отсечения, строка для карточки)."""
    st = st or get_bot_settings()
    txt = f"🎯 Катализатор: {cat['score']}/100" + (f" ({', '.join(cat['notes'])})" if cat["notes"] else " (не найден)")
    if cat.get("veto"):                                  # v53: вето «новость/драйвер против» держится всегда
        return False, "veto", txt + f" - ⛔ {cat['veto']}"
    if not int(st.get("catalyst_required", 1) or 0):
        return True, "", txt
    if cat["score"] < float(st.get("min_catalyst_score", 35)):
        return False, ("priced_in" if cat.get("priced_in") and not cat["parts"].get("news") else "no_driver"), \
            txt + f" - ниже порога {st.get('min_catalyst_score')}: нет драйвера"
    return True, "", txt

async def catalyst_radar_loop(app) -> None:
    """Раз в 2 минуты: новости -> катализаторы, драйверы, новостной сканер (раньше - раз в 10 минут;
    для ликвидных новость живёт 10 минут, т.е. половину окна просто не видели)."""
    while True:
        try:
            _update_heartbeat("catalyst_radar")
            now = msk_now()
            t = now.hour * 60 + now.minute
            if is_trading_day_moex() and 6 * 60 + 50 <= t < 23 * 60 + 50:
                await update_driver_contracts()
                await asyncio.gather(update_catalyst_news(), update_drivers(), return_exceptions=True)
                if SCANNER_CHAT_IDS:
                    await run_news_driven_scan(app)
        except Exception as e:
            logger.error(f"catalyst_radar_loop: {e}", exc_info=True)
        await asyncio.sleep(120)

# ───────── сторож данных и ежедневный отчёт ─────────
_health: dict = {"candles": [0, 0]}
_alert_ts: dict = {}

def health_note(ok: bool) -> None:
    _health["candles"][0 if ok else 1] += 1

async def _alert(app, key: str, text: str, cooldown: int = 1800) -> None:
    if time.time() - _alert_ts.get(key, 0) < cooldown:
        return
    _alert_ts[key] = time.time()
    targets = [int(ADMIN_CHAT_ID)] if ADMIN_CHAT_ID else list(SCANNER_CHAT_IDS)
    for chat in targets:
        try:
            await app.bot.send_message(chat, text, parse_mode="HTML")
        except Exception as e:
            logger.warning(f"alert {key}: {e}")

async def data_health_loop(app) -> None:
    while True:
        await asyncio.sleep(120)
        try:
            _update_heartbeat("data_health")
            now = msk_now()
            t = now.hour * 60 + now.minute
            if not (is_trading_day_moex() and 7 * 60 <= t < 23 * 60 + 45):
                _health["candles"] = [0, 0]
                continue
            ok, bad = _health["candles"]
            _health["candles"] = [0, 0]
            if ok + bad >= 15 and bad / (ok + bad) >= 0.3:
                await _alert(app, "candles", f"🔴 <b>Сбой данных:</b> {bad} из {ok + bad} запросов свечей не удались за 2 мин.\n"
                                              f"Сигналы могут быть неполными. Счётчики: {_data_fail_counts}")
            last = _scanner_state.get("last_scan_ts", 0)
            if last and time.time() - last > 25 * 60:
                await _alert(app, "scan_stale", f"🔴 <b>Сканер акций не завершал цикл {int((time.time() - last) / 60)} мин.</b>")
            hb = _LOOP_HEARTBEATS.get("autotrade", 0)
            if _at_get_state()["positions"] and time.time() - hb > 180:
                await _alert(app, "at_stale", "🚨 <b>Менеджер автоторговли не отвечает при открытых позициях!</b> "
                                               "Серверные стопы на бирже работают, но проверь бота.", 600)
            dead = sum(1 for u, v in _RSS_DEAD.items() if v[0] > time.time())
            if RUSSIAN_NEWS_RSS and dead / len(RUSSIAN_NEWS_RSS) >= 0.6:
                await _alert(app, "rss", f"🟠 <b>Новостные ленты:</b> недоступно {dead} из {len(RUSSIAN_NEWS_RSS)}. "
                                          f"Катализаторы по новостям будут неполными.", 7200)
            for _msg in news_health_alerts():
                await _alert(app, "news_" + _msg[:30], _msg, 3600)
        except Exception as e:
            logger.warning(f"data_health_loop: {e}")

def build_daily_report() -> str:
    today = msk_now().date()
    f = dict(_funnel)
    L = [f"📋 <b>Отчёт за {today:%d.%m.%Y}</b>", ""]
    L.append(f"<b>Воронка (акции, v1):</b> просмотрено {f.get('scanned', 0)}, с направлением {f.get('direction', 0)}, "
             f"тех. сигналов {f.get('signal_tech', 0)}, отправлено {f.get('signal_sent', 0)}")
    cuts = sorted(((k[4:], v) for k, v in f.items() if k.startswith("cut_")), key=lambda x: -x[1])
    if cuts:
        L.append("Отсечено: " + ", ".join(f"{FUNNEL_NAMES.get(k, k)} {v}" for k, v in cuts))
    L.append("")
    try:
        ent = [e for e in _lrange_log(RK_OUTCOME_STATS, 500) if str(e.get("resolved_ts", ""))[:10] == today.isoformat()
               or _utc_iso_to_msk_date(e.get("resolved_ts")) == today]
    except Exception:
        ent = []
    if ent:
        tp = sum(1 for e in ent if "tp" in e.get("outcome", ""))
        sl = sum(1 for e in ent if e.get("outcome") == "sl_hit")
        n = len(ent)
        L.append(f"<b>Исходы сигналов:</b> {n} (TP {tp}, SL {sl}, без движения {n - tp - sl}); "
                 f"средний P&L {sum(e.get('pnl_pct', 0) for e in ent) / n:+.2f}%, "
                 f"MFE {sum(e.get('mfe_pct', 0) for e in ent) / n:+.2f}% / MAE {sum(e.get('mae_pct', 0) for e in ent) / n:+.2f}%")
    else:
        L.append("<b>Исходы сигналов:</b> за сегодня пока нет закрытых.")
    st = _at_get_state()
    closed = [c for c in st.get("closed", []) if _utc_iso_to_msk_date(c.get("ts")) == today]
    slips = [s["pct"] for s in st.get("slips", []) if s.get("day") == today.isoformat()]
    L.append("")
    L.append(f"<b>Автоторговля {AT_MODE_TAG.get(at_get_mode())}:</b> результат {st.get('realized_today', 0):+.0f} ₽, "
             f"сделок закрыто {len(closed)}, открыто {len([p for p in st['positions'].values() if p.get('state') == 'open'])}"
             + (f", проскальзывание входа ≈{sum(slips) / len(slips):+.2f}%" if slips else ""))
    L.append(f"Входов: {f.get('at_open', 0)}, пропусков: {f.get('at_skip', 0)}")
    L.append("")
    drv_txt = ", ".join("%s %+.1f%%" % (a, v["chg1h"]) for a, v in _driver_state.items()) or "нет данных"
    L.append("<b>Данные:</b> сбои дневок %d, HTF %d; драйверы: %s" % (
        _data_fail_counts.get("daily", 0), _data_fail_counts.get("htf", 0), drv_txt))
    return "\n".join(L)

def _utc_iso_to_msk_date(s):
    try:
        d = datetime.fromisoformat(str(s).replace("Z", "+00:00"))
        if d.tzinfo is None:
            d = d.replace(tzinfo=timezone.utc)
        return d.astimezone(MSK_TZ).date()
    except Exception:
        return None

async def daily_report_loop(app) -> None:
    sent: set = set()
    while True:
        await asyncio.sleep(60)
        try:
            now = msk_now()
            if now.weekday() >= 5:
                continue
            for slot in ((19, 10), (23, 55)):
                key = (now.date(), slot)
                if (now.hour, now.minute) == slot and key not in sent:
                    sent.add(key)
                    await _alert(app, f"report_{slot}", build_daily_report(), 3600)
        except Exception as e:
            logger.warning(f"daily_report_loop: {e}")

@admin_only
async def cmd_report(update: Update, context: ContextTypes.DEFAULT_TYPE):
    await update.message.reply_text(build_daily_report(), parse_mode="HTML")


async def post_init(app):
    
    try:
        await app.bot.delete_webhook(drop_pending_updates=True)
        logger.info("Startup: webhook cleared, pending updates dropped")
    except Exception as e:
        logger.warning(f"Startup: delete_webhook failed: {e}")

    await _set_bot_commands(app)

    loaded = _load_figi_from_file()
    if loaded:
        logger.info(f"Startup: loaded {loaded} FIGIs from file")
    else:
        logger.warning("Startup: cache cleared, starting fresh.")

    if _gemini_client and GEMINI_MODEL:
        logger.info(f"✅ Gemini ready: {GEMINI_MODEL} (google-genai SDK)")
    else:
        logger.warning("⚠️ Gemini недоступен - нет ключа или ошибка инициализации")
    if groq_client:
        logger.info(f"✅ Groq ready (fallback): {GROQ_MODELS[0]}")
    else:
        logger.warning("⚠️ Groq недоступен - нет ключа GROQ_API_KEY")

    _safe_redis_cleanup()

    _rss_check_urls = COMMODITY_NEWS_RSS[:3]  
    session = _get_http_session()
    headers = {"User-Agent": "Mozilla/5.0 (compatible; MOEXBot/1.0)"}
    for url in _rss_check_urls:
        try:
            async with session.get(url, headers=headers, timeout=aiohttp.ClientTimeout(total=8)) as resp:
                if resp.status == 200:
                    logger.info(f"Startup RSS check OK: {url}")
                else:
                    logger.warning(f"Startup RSS check FAIL {resp.status}: {url} - источник будет пропускаться")
        except Exception as e:
            logger.warning(f"Startup RSS check ERROR: {url} - {e}")

    asyncio.create_task(auto_update_figi_loop())
    asyncio.create_task(auto_update_calendar())

    try:
        await asyncio.wait_for(fetch_nearest_futures(), timeout=25.0)
    except asyncio.TimeoutError:
        logger.warning("Startup: обновление FIGI фьючерсов не успело за 25с, "
                       "продолжаю с текущими данными")
    except Exception as e:
        logger.warning(f"Startup: fetch_nearest_futures упала ({e})")
    asyncio.create_task(auto_update_futures_loop())

    asyncio.create_task(scanner_loop(app))
    asyncio.create_task(retro_check_signals_loop())
    asyncio.create_task(run_geopolitical_scan())
    asyncio.create_task(run_weekend_briefing_loop(app))
    asyncio.create_task(monitor_trades_loop(app, fetch_last_price_tinkoff))
    try:
        _n = apply_figi_overrides()
        if _n:
            logger.info(f"FIGI: применено исправленных идентификаторов: {_n}")
    except Exception as _e:
        logger.warning(f"apply_figi_overrides: {_e}")
    asyncio.create_task(at_manager_loop(app))
    asyncio.create_task(catalyst_radar_loop(app))   # новости -> катализаторы, драйверы, новостной сканер раз в 2 мин
    asyncio.create_task(rvol_warmup_loop(app))      # профили объёма по времени суток
    asyncio.create_task(data_health_loop(app))      # сторож данных
    asyncio.create_task(daily_report_loop(app))     # отчёты 19:10 и 23:55
    asyncio.create_task(news_ingest_loop(app))      # новостной движок v2: приём и разбор лент раз в минуту
    asyncio.create_task(news_reaction_loop(app))
    asyncio.create_task(news_event_study_loop(app))
    asyncio.create_task(paper_swing_loop(app))
    asyncio.create_task(morning_briefing_loop(app))    # реакция цены на типы событий (обратная связь)   # автоторговля: ведёт позиции (при OFF - только уже открытые)
    asyncio.create_task(_calendar_loop())
    asyncio.create_task(start_web_server())
    # Автоматическая диагностика при старте (если указан ADMIN_CHAT_ID)
    if ADMIN_CHAT_ID:
        try:
            report = await _build_diagnostics_report()
            text = "\n".join(report)
            await app.bot.send_message(int(ADMIN_CHAT_ID), text, parse_mode="HTML")
            logger.info("Startup diagnostics sent to ADMIN_CHAT_ID")
        except Exception as e:
            logger.warning(f"Startup diagnostics send failed: {e}")
    elif SCANNER_CHAT_IDS:
        try:
            report = await _build_diagnostics_report()
            text = "\n".join(report)
            for cid in SCANNER_CHAT_IDS:
                try:
                    await app.bot.send_message(cid, text, parse_mode="HTML")
                except Exception:
                    pass
            logger.info(f"Startup diagnostics sent to {len(SCANNER_CHAT_IDS)} chats")
        except Exception as e:
            logger.warning(f"Startup diagnostics send failed: {e}")
    else:
        logger.info("No ADMIN_CHAT_ID or SCANNER_CHAT_IDS - diagnostics skipped")
    
    logger.info("🚀 MOEX Railway Bot fully initialized")




async def cmd_diagnostics(update: Update, context: ContextTypes.DEFAULT_TYPE):
    """Полная проверка работоспособности всех компонентов бота."""
    report = await _build_diagnostics_report()
    await update.message.reply_text("\n".join(report), parse_mode="HTML")


async def _build_diagnostics_report() -> list[str]:
    """Собирает отчёт диагностики со всеми 15 проверками системы."""
    status = {"✅": [], "❌": [], "⚠️": []}
    
    # 1. Проверка Telegram API
    if TELEGRAM_TOKEN:
        status["✅"].append("🔑 Телеграм API: токен настроен")
    else:
        status["❌"].append("🔑 Телеграм API: ТОКЕН не настроен")
    
    # 2. Проверка Redis подключения
    try:
        redis = _get_redis()
        if redis:
            status["✅"].append("🗄 Redis: соединение успешно")
        else:
            status["⚠️"].append("🗄 Redis: не подключено (используются локальные файлы)")
    except Exception as e:
        status["❌"].append(f"🗄 Redis: ошибка - {e}")
    
    # 2.5 AI Toggle status
    if get_ai_enabled():
        status["✅"].append("🤖 ИИ-режим: ВКЛЁН (Gemini + Groq + OpenRouter)")
    else:
        status["⚠️"].append("🤖 ИИ-режим: ВЫКЛЁН (сканер работает без ИИ)")
    
    # 3. Проверка Gemini AI
    if google_genai and GEMINI_API_KEY:
        try:
            _gemini_client = google_genai.Client(api_key=GEMINI_API_KEY)
            status["✅"].append(f"🤖 Gemini AI: {GEMINI_MODEL} готов")
        except Exception:
            status["⚠️"].append("🤖 Gemini AI: ключ настроен, но клиент не откликается")
    else:
        status["❌"].append("🤖 Gemini AI: не подключен (нет ключа)")
    
    # 4. Проверка Groq AI
    if Groq and GROQ_API_KEY:
        status["✅"].append(f"🧠 Groq AI: {GROQ_MODELS[0]} готов")
    else:
        status["❌"].append("🧠 Groq AI: не подключен (нет ключа)")

    # 4.5. Проверка OpenRouter
    if OPENROUTER_API_KEY:
        status["✅"].append("🌐 OpenRouter API: ключ настроен")
    else:
        status["⚠️"].append("🌐 OpenRouter API: нет ключа")

    # 4.6. Реальное состояние ИИ-провайдеров: ключ есть != ответ идёт (квоты, снятые модели, оплата)
    _ai_sum = _ai_status_summary()
    if _ai_sum:
        status["⚠️"].append(f"🤖 ИИ не отвечает: {_ai_sum}")
    elif _last_ai_provider:
        status["✅"].append(f"🤖 ИИ отвечает: {_last_ai_provider}")

    # 5. Проверка Tinkoff API
    if TINKOFF_TOKEN:
        status["✅"].append("💰 Tinkoff API: токен настроен (SSL Bypass OK)")
    else:
        status["⚠️"].append("💰 Tinkoff API: нет токена")

    # 5.1. Тест Tinkoff API (свечи SBER)
    if TINKOFF_TOKEN:
        try:
            figi_sber = MOEX_STOCKS.get("SBER", (None,))[0]
            if figi_sber:
                df_test = await fetch_candles_tinkoff(figi_sber, "CANDLE_INTERVAL_DAY", 5)
                if df_test is not None and len(df_test) > 0:
                    status["✅"].append(f"📊 Tinkoff свечи SBER: {len(df_test)} свечей (OK)")
                else:
                    status["❌"].append("📊 Tinkoff свечи SBER: пустой ответ от API")
        except Exception as tinkoff_err:
            status["⚠️"].append(f"📊 Tinkoff API тест: {tinkoff_err}")

    # 6. Проверка RSS источников и личного RSSHub
    russian_count = len(RUSSIAN_NEWS_RSS)
    commodity_count = len(COMMODITY_NEWS_RSS)
    total_rss = russian_count + commodity_count
    status["✅"].append(f"📰 RSS источников настроено: {total_rss} (РФ + ТГ: {russian_count}, Мировые: {commodity_count})")

    if RSSHUB_URL:
        test_url = f"{RSSHUB_URL}/telegram/channel/markettwits"
        try:
            session = _get_http_session()
            async with session.get(test_url, timeout=aiohttp.ClientTimeout(total=10)) as resp:
                if resp.status == 200:
                    status["✅"].append(f"📡 Личный RSSHub ({RSSHUB_URL}): РАБОТАЕТ (HTTP 200 OK)")
                else:
                    status["⚠️"].append(f"📡 Личный RSSHub ({RSSHUB_URL}): отвечает HTTP {resp.status}")
        except Exception as rss_err:
            err_msg = str(rss_err) or "Таймаут/Пробуждение сервера"
            status["⚠️"].append(f"📡 Личный RSSHub ({RSSHUB_URL}): {err_msg}")
    else:
        status["⚠️"].append("📡 RSSHub: переменная RSSHUB_URL не задана в Railway")
    
    # 7. Проверка календаря событий
    try:
        if MOEX_HOLIDAYS_2026 and len(MOEX_HOLIDAYS_2026) > 0:
            status["✅"].append(f"📅 Календарь: {len(MOEX_HOLIDAYS_2026)} праздников настроено")
        else:
            status["⚠️"].append("📅 Календарь: может быть устарел")
    except Exception:
        status["❌"].append("📅 Календарь: данные не найдены")
    
    # 8. Проверка списка инструментов
    if len(MOEX_STOCKS) > 50:
        status["✅"].append(f"📋 Инструменты: настроено {len(MOEX_STOCKS)} инструментов")
    else:
        status["⚠️"].append(f"📋 Инструменты: настроено {len(MOEX_STOCKS)} инструментов")
    
    # 9. Проверка фьючерсов
    if len(FUTURES) > 0:
        status["✅"].append(f"🔄 Фьючерсы: настроено {len(FUTURES)} инструментов")
    else:
        status["❌"].append("🔄 Фьючерсы: не настроены")
    
    # 10. Проверка watchlist
    try:
        watchlist = load_watchlist()
        if len(watchlist) > 0:
            status["✅"].append(f"⭐ Watchlist: настроено {len(watchlist)} инструментов")
        else:
            status["⚠️"].append("⭐ Watchlist: настроено 0 инструментов (дефолт)")
    except Exception:
        status["❌"].append("⭐ Watchlist: ошибка загрузки")
    
    # 11. Проверка web-сервера
    try:
        from moex_web_server import start_web_server
        status["✅"].append("🌐 Web-сервер: модуль доступен")
    except ImportError:
        status["⚠️"].append("🌐 Web-сервер: встроен в главный файл")
    except Exception as e:
        status["❌"].append(f"🌐 Web-сервер: ошибка - {e}")
    
    # 12. Сканер и Geo-политический сканер
    try:
        if scanner_loop and callable(scanner_loop):
            status["✅"].append("🔍 Сканер: функция доступна")
    except Exception:
        status["❌"].append("🔍 Сканер: ошибка")

    try:
        if run_geopolitical_scan and callable(run_geopolitical_scan):
            status["✅"].append("🌍 Geo-политический сканер: доступен")
    except Exception:
        status["❌"].append("🌍 Geo-политический сканер: ошибка")

    # 13. 💓 ПРОВЕРКА ПУЛЬСА (HEARTBEAT) ФОНОВЫХ ЗАДАЧ
    now = time.time()
    hb_scanner = _LOOP_HEARTBEATS.get("scanner_loop", 0)
    if hb_scanner > 0 and (now - hb_scanner) < 2400:
        status["✅"].append(f"💓 Пульс автосканера: активен ({int((now-hb_scanner)/60)}м назад)")
    else:
        status["⚠️"].append("💓 Пульс автосканера: пока не отбился или еще не запускался")
    
    # 14. Проверка ключей Redis
    try:
        r = _get_redis()
        if r:
            problem_keys = []
            for test_key in [RK_CHAT_DATA, RK_SECTOR_MODIFIERS, RK_SIGNAL_OUTCOMES, RK_OUTCOME_STATS, RK_SIGNAL_LOG]:
                if r.exists(test_key) and r.type(test_key) == "string":
                    problem_keys.append(test_key)
            if problem_keys:
                status["❌"].append(f"🗄 Redis: {len(problem_keys)} ключей имеют неверный тип")
            else:
                status["✅"].append("🗄 Redis: типы ключей корректны")
    except Exception:
        pass
    
    # Форматирование отчета
    report = ["🔧 <b>Диагностика бота - полная проверка</b>\n\n"]
    
    if status["✅"]:
        report.append(f"<b>✅ РАБОТАЕТ ({len(status['✅'])})</b>")
        for item in status["✅"]: report.append(f"  {item}")
        report.append("")
    
    if status["⚠️"]:
        report.append(f"<b>⚠️ ПРЕДУПРЕЖДЕНИЯ ({len(status['⚠️'])})</b>")
        for item in status["⚠️"]: report.append(f"  {item}")
        report.append("")
    
    if status["❌"]:
        report.append(f"<b>❌ ОШИБКИ ({len(status['❌'])})</b>")
        for item in status["❌"]: report.append(f"  {item}")
    
    total = len(status["✅"]) + len(status["⚠️"]) + len(status["❌"])
    failed = len(status["❌"])
    warnings = len(status["⚠️"])
    
    report.append(f"\n<b>Статистика:</b> всего {total} компонентов, ошибок {failed}, предупреждений {warnings}")
    
    if failed == 0:
        report.append("🎉 <b>Все системы в порядке!</b>")
    else:
        report.append("⚠️ <b>Есть критические ошибки</b>")
    
    return report 


def main():
    if not TELEGRAM_TOKEN:
        raise RuntimeError("TELEGRAM_TOKEN отсутствует в настройках среды.")

    persistence = None
    if REDIS_URL and (REDIS_URL.startswith("redis://") or REDIS_URL.startswith("rediss://")):
        try:
            persistence = RedisChatDataPersistence()
            logger.info("Применение RedisChatDataPersistence для сохранения сессий")
        except Exception as pe:
            logger.warning(f"Не удалось инициализировать RedisChatDataPersistence: {pe}")
            persistence = None

    builder = (
        Application.builder()
        .token(TELEGRAM_TOKEN)
        .post_init(post_init)
        .post_shutdown(_on_shutdown)
        .connect_timeout(30)
        .read_timeout(30)
        .write_timeout(30)
    )
    if persistence:
        builder = builder.persistence(persistence)

    application = builder.build()

    application.add_handler(CommandHandler("start", cmd_start))
    application.add_handler(CommandHandler("menu", cmd_menu))
    application.add_handler(CommandHandler("analyze", cmd_analyze))
    application.add_handler(CommandHandler("scan", cmd_scan))
    application.add_handler(CommandHandler("news", cmd_news))
    application.add_handler(CommandHandler("market", cmd_market))
    application.add_handler(CommandHandler("mode", cmd_mode))
    application.add_handler(CommandHandler("tf", cmd_tf))
    application.add_handler(CommandHandler("trades", cmd_trades))
    application.add_handler(CommandHandler("export_log", cmd_export_log))
    application.add_handler(CommandHandler("open_trade", cmd_open_trade))
    application.add_handler(CommandHandler("close_trade", cmd_close_trade))
    application.add_handler(CommandHandler("watchlist", cmd_watchlist))
    application.add_handler(CommandHandler("all_tickers", cmd_all_tickers))
    application.add_handler(CommandHandler("add", cmd_add))
    application.add_handler(CommandHandler("remove", cmd_remove))
    application.add_handler(CommandHandler("clear_watchlist", cmd_clear_watchlist))
    application.add_handler(CommandHandler("add_sector", cmd_add_sector))
    application.add_handler(CommandHandler("add_all", cmd_add_all))
    application.add_handler(CommandHandler("scan_start", cmd_scan_start))
    application.add_handler(CommandHandler("scan_stop", cmd_scan_stop))
    application.add_handler(CommandHandler("update_figi",    cmd_update_figi))
    application.add_handler(CommandHandler("calendar",        cmd_calendar))
    application.add_handler(CommandHandler("calendar_add",    cmd_calendar_add))
    application.add_handler(CommandHandler("futures",        cmd_futures))
    application.add_handler(CommandHandler("futures_list",   cmd_futures_list))
    application.add_handler(CommandHandler("scan_futures",   cmd_scan_futures))
    application.add_handler(CommandHandler("fadd",           cmd_fadd))
    application.add_handler(CommandHandler("fadd_all",       cmd_fadd_all))
    application.add_handler(CommandHandler("fremove",        cmd_fremove))
    application.add_handler(CommandHandler("pd",             cmd_pump_dump))
    application.add_handler(CommandHandler("stats",          cmd_stats))
    application.add_handler(CommandHandler("settings",       cmd_settings))
    application.add_handler(CommandHandler("outcome_stats",  cmd_outcome_stats))
    application.add_handler(CommandHandler("pbstats", cmd_pbstats))
    application.add_handler(CommandHandler("compare", cmd_compare))
    application.add_handler(CommandHandler("export_all", cmd_export_all))
    application.add_handler(CommandHandler("tlscheck", cmd_tlscheck))
    application.add_handler(CommandHandler("why",             cmd_why))
    application.add_handler(CommandHandler("sectors",        cmd_sectors))
    application.add_handler(CommandHandler("whysector",      cmd_whysector))
    application.add_handler(CommandHandler("digest",         cmd_digest))
    application.add_handler(CommandHandler("sentiment",      cmd_sentiment))
    application.add_handler(CommandHandler("longshort",      cmd_sentiment))
    application.add_handler(CommandHandler("flow",           cmd_flow))
    application.add_handler(CommandHandler("buysell",        cmd_flow))
    application.add_handler(CommandHandler("flowcheck",      cmd_flowcheck))
    application.add_handler(CommandHandler("diagnostics", cmd_diagnostics))
    application.add_handler(CommandHandler("ai", cmd_ai_toggle))
    application.add_handler(CommandHandler("futures_toggle", cmd_futures_toggle))
    application.add_handler(CommandHandler("weekend", cmd_weekend_toggle))
    application.add_handler(CommandHandler("ai_memory", cmd_ai_memory))
    application.add_handler(CommandHandler("autotrade", cmd_autotrade))
    application.add_handler(CommandHandler("panic", cmd_panic))
    application.add_handler(CommandHandler("report", cmd_report))
    application.add_handler(CommandHandler("newsstatus", cmd_newsstatus))
    application.add_handler(CommandHandler("newsretry", cmd_newsretry))
    application.add_handler(CommandHandler("newsaudit", cmd_newsaudit))
    application.add_handler(CommandHandler("newsstats", cmd_newsstats))
    application.add_handler(CommandHandler("events", cmd_events))
    application.add_handler(CommandHandler("paper", cmd_paper))
    application.add_handler(CommandHandler("morning", cmd_morning))
    application.add_handler(CallbackQueryHandler(autotrade_callback, pattern=r"^at:"))   # до общего обработчика
    application.add_handler(CallbackQueryHandler(flow_callback, pattern=r"^fl:"))   # до общего обработчика
    application.add_handler(CallbackQueryHandler(callback_handler))
    application.add_handler(MessageHandler(filters.TEXT & ~filters.COMMAND, handle_message))

    async def error_handler(update, context):
        err = context.error
        if "Conflict" in str(err):
            logger.warning(f"Conflict (другой инстанс?): {err}")
            return
        logger.error(f"Update error: {err}", exc_info=context.error)

    application.add_error_handler(error_handler)

    logger.info("Bot starting in polling mode...")

    application.run_polling(
        allowed_updates=["message", "callback_query"],
        drop_pending_updates=False,  
        poll_interval=2.0,
        timeout=30,
    )

if __name__ == "__main__":
    main()
