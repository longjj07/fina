#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
A股 / 港股 / 美股 桌面看盘 + A股选股器 (零依赖: Python 标准库 + Tkinter)

数据源:
  - 自选股 / 指数: 新浪 hq.sinajs.cn 批量(主) + 腾讯 qt.gtimg.cn 回退
  - 美股数据:      Nasdaq summary/historical + Yahoo chart/news + SEC 财务
  - 加密货币:      Binance 24h ticker/日K/逐笔 (主) + OKX 回退
  - 选股器:        新浪 A股全市场列表 + 东财批量量比/换手, 腾讯单只回退
  - 历史日K:       腾讯 fqkline -> 新浪 -> 东财 kline (美股: Yahoo -> 腾讯 -> 新浪 -> Nasdaq -> 东财)
  所有数据源均带备用域名/镜像自动切换, 主地址不可用时自动回退, 详见 README「数据源」。
  - 分笔成交:      腾讯(A股) / 东财(港美股) / Binance(加密) / Yahoo 1分钟分时
  - 综合评估:      基本面(腾讯估值字段) + 24h消息面 + K线技术面 + 买入区间
  - 因子选股:      factor_engine.py (个股/ETF/加密货币, RankIC/ICIR + 次日标注)
  - 问财选股:      同花顺 iwencai 自然语言筛选 (纯标准库直连新版网页接口, 需浏览器登录cookie)
均为免费、免密钥、大陆可直连。行情为延时行情(美股/港股约15分钟, A股盘中约3秒), 仅供监控参考,
不构成任何投资建议。

运行:  python stock_monitor.py
"""

import calendar
import csv
import json
import logging
import logging.handlers
import math
import os
import queue
import re
import shutil
import socket
import threading
import time
import urllib.request
import urllib.parse
import urllib.error
import webbrowser
from concurrent.futures import ThreadPoolExecutor

import tkinter as tk
from tkinter import ttk, messagebox, filedialog
import tkinter.font as tkfont

try:
    import factor_engine
except Exception:
    factor_engine = None

try:
    import cache_db
except Exception:
    cache_db = None

try:
    import executor as binance_exec
except Exception:
    binance_exec = None

import tkinter as tk
from tkinter import ttk, messagebox

# ---------------------------------------------------------------------------
# 常量与配置
# ---------------------------------------------------------------------------

CONFIG_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "stock_monitor_config.json")


def wencai_cookie_path():
    """问财 cookie 的本地文件: 与配置同目录的 wencai_cookie.local(已 .gitignore, 不随仓库同步)。

    路径跟随 CONFIG_FILE 所在目录, 测试重定向 CONFIG_FILE 时不会碰到真实 cookie 文件。
    """
    return os.path.join(os.path.dirname(os.path.abspath(CONFIG_FILE)),
                        "wencai_cookie.local")


def clean_wencai_cookie(cookie):
    """去掉首尾空白/引号(浏览器控制台复制的字符串常带外层引号或末尾省略号)。"""
    s = (cookie or "").strip()
    for _ in range(2):
        if len(s) >= 2 and s[0] == s[-1] and s[0] in ("'", '"'):
            s = s[1:-1].strip()
        elif s[:1] in ("'", '"'):
            s = s[1:].strip()
        elif s[-1:] in ("'", '"'):
            s = s[:-1].strip()
    return s


_WENCAI_COOKIE_KEYS = ("user", "userid", "ticket", "utk", "sess_tk", "THSSESSID")


def wencai_cookie_problem(cookie):
    """检查 cookie 是否像一份完整的问财登录态; 返回问题描述, 空串表示通过。"""
    s = clean_wencai_cookie(cookie)
    if not s:
        return "Cookie 为空"
    if "…" in s or s.endswith("..."):
        return f"Cookie 被截断(含省略号 …, 当前仅 {len(s)} 字符)"
    names = set()
    for seg in s.split(";"):
        if "=" in seg:
            names.add(seg.split("=", 1)[0].strip())
    missing = [k for k in _WENCAI_COOKIE_KEYS if k not in names]
    if missing:
        return f"Cookie 不完整(仅 {len(s)} 字符), 缺少: {', '.join(missing)}"
    if len(s) < 500:
        return f"Cookie 过短(仅 {len(s)} 字符), 很可能只复制了一部分"
    return ""


def load_wencai_cookie():
    try:
        with open(wencai_cookie_path(), "r", encoding="utf-8") as f:
            return clean_wencai_cookie(f.read())
    except Exception:
        return ""


def save_wencai_cookie(cookie):
    cookie = clean_wencai_cookie(cookie)
    path = wencai_cookie_path()
    try:
        with open(path, "w", encoding="utf-8") as f:
            f.write(cookie)
        try:
            os.chmod(path, 0o600)
        except Exception:
            pass
        return True
    except Exception as e:
        try:
            _LOG.warning("问财 cookie 本地保存失败: %s", e)
        except Exception:
            pass
        return False


# 默认自选股: 美股 + A股 + 港股 混排示例
DEFAULT_WATCHLIST = [
    "AAPL", "MSFT", "NVDA", "GOOGL", "AMZN", "META", "TSLA", "AVGO", "AMD", "NFLX",
    "JPM", "V", "MA", "COST", "HD", "UNH", "XOM", "JNJ", "WMT", "PG",
    "600519", "300750", "000858", "00700", "09988", "03690",
    "BTC", "ETH",
]

# 顶部指数: (显示名, 腾讯代码)
INDEXES = [
    ("上证指数", "sh000001"),
    ("深证成指", "sz399001"),
    ("创业板指", "sz399006"),
    ("恒生指数", "hkHSI"),
    ("道琼斯",   "usDJI"),
    ("纳斯达克", "usIXIC"),
    ("标普500",  "usINX"),
]

MARKET_LABEL = {"us": "美股", "sh": "沪A", "sz": "深A", "bj": "北A", "hk": "港股", "cr": "加密货币"}

BINANCE_TICKER_URL = "https://data-api.binance.vision/api/v3/ticker/24hr?symbols={symbols}"
BINANCE_KLINES_URL = ("https://data-api.binance.vision/api/v3/klines?"
                      "symbol={sym}&interval=1d&limit={n}")
BINANCE_TRADES_URL = "https://data-api.binance.vision/api/v3/trades?symbol={sym}&limit={n}"
OKX_TICKERS_URL = "https://www.okx.com/api/v5/market/tickers?instType=SPOT"
OKX_CANDLES_URL = "https://www.okx.com/api/v5/market/candles?instId={inst}&bar=1D&limit={n}"
OKX_TRADES_URL = "https://www.okx.com/api/v5/market/trades?instId={inst}&limit={n}"
# 加密第三/第四备用源: Coinbase Exchange 公共行情(无地区限制) + CoinGecko 市值榜
COINBASE_API = "https://api.exchange.coinbase.com"
COINBASE_STATS_URL = COINBASE_API + "/products/{prod}/stats"
COINBASE_CANDLES_URL = COINBASE_API + "/products/{prod}/candles?granularity=86400"
COINBASE_TRADES_URL = COINBASE_API + "/products/{prod}/trades?limit={n}"
COINGECKO_MARKETS_URL = ("https://api.coingecko.com/api/v3/coins/markets?vs_currency=usd"
                         "&order=market_cap_desc&per_page=100&page=1"
                         "&price_change_percentage=24h")
NASDAQ_SUMMARY_URL = "https://api.nasdaq.com/api/quote/{sym}/summary?assetclass=stocks"
NASDAQ_HIST_URL = ("https://api.nasdaq.com/api/quote/{sym}/historical?assetclass=stocks"
                   "&fromdate={fromdate}&limit={n}")
# Yahoo 接口地址保留为可配置: FINA_YAHOO_BASE 可换成镜像/代理地址
YAHOO_BASE = os.environ.get("FINA_YAHOO_BASE",
                            "https://query1.finance.yahoo.com").rstrip("/")
YAHOO_SEARCH_URL = (YAHOO_BASE + "/v1/finance/search?"
                    "q={sym}&quotesCount=1&newsCount={n}")
SEC_TICKERS_URL = "https://www.sec.gov/files/company_tickers.json"
SEC_CONCEPT_URL = "https://data.sec.gov/api/xbrl/companyconcept/CIK{cik}/{tax}/{tag}.json"
SEC_UA = {"User-Agent": "fina-research/1.0 (research@example.com)"}

# 常见币种: 裸代码直接识别为加密货币; 其他币种可用 cr:代码 显式指定
CRYPTO_SYMBOLS = {
    "BTC", "ETH", "BNB", "SOL", "XRP", "ADA", "DOGE", "AVAX", "LINK", "DOT",
    "TRX", "TON", "SHIB", "LTC", "BCH", "UNI", "APT", "ARB", "OP", "SUI",
    "PEPE", "WIF", "NEAR", "ATOM", "FIL", "INJ", "SEI", "TIA", "ETC", "XLM",
    "HBAR", "ICP", "RENDER", "FET", "TAO", "ONDO", "JUP", "PYTH", "BONK",
    "FLOKI", "AAVE", "MKR", "CRV", "ALGO", "VET", "STX", "IMX", "GRT", "SAND",
    "MANA", "AXS", "GALA", "THETA", "RUNE", "KAS", "ENA", "WLD", "JTO", "STRK",
    "ZK", "PENDLE", "LDO", "EIGEN", "ZEC", "XMR", "DASH", "COMP", "SNX", "1INCH",
}
CRYPTO_STABLE = {
    "USDC", "FDUSD", "TUSD", "DAI", "USDP", "BUSD", "EUR", "AEUR", "USDD",
    "PYUSD", "USD1", "XAUT", "PAXG",
}

UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"}
SINA_HDR = {"User-Agent": UA["User-Agent"], "Referer": "https://finance.sina.com.cn/"}
SINA_LIST_URL = ("https://vip.stock.finance.sina.com.cn/quotes_service/api/json_v2.php/"
                 "Market_Center.getHQNodeData?page={page}&num={num}&sort=changepercent&asc=0&node=hs_a&symbol=")
EM_UT = "bd1d9ddb04089700cf9c27f6f7426281"
EM_HDR = {"User-Agent": UA["User-Agent"], "Referer": "https://quote.eastmoney.com/"}
EM_ULIST_URL = ("https://push2.eastmoney.com/api/qt/ulist.np/get?fltt=2&invt=2"
                "&secids={secids}&ut=" + EM_UT +
                "&fields=f2,f3,f4,f5,f6,f8,f10,f12,f13,f14,f15,f16,f17,f18,f124")
EM_DETAILS_URL = ("https://push2.eastmoney.com/api/qt/stock/details/get?secid={secid}"
                  "&ut=" + EM_UT +
                  "&fields1=f1,f2,f3,f4&fields2=f51,f52,f53,f54,f55&pos=-{n}")
EM_QUOTE_GET_URL = ("https://push2.eastmoney.com/api/qt/stock/get?fltt=2&invt=2"
                    "&secid={secid}&fields={fields}")
EM_INDEX_SECIDS = {
    "sh000001": "1.000001",
    "sz399001": "0.399001",
    "sz399006": "0.399006",
    "hkHSI": "100.HSI",
    "usDJI": "100.DJIA",
    "usIXIC": "100.NDX",
    "usINX": "100.SPX",
}
EM_US_SUFFIX = {105: "OQ", 106: "N", 107: "A"}
SINA_HQ_URL = "https://hq.sinajs.cn/list={codes}"
YAHOO_CHART_URL = (YAHOO_BASE + "/v8/finance/chart/"
                   "{sym}?interval=1m&range=1d")
YAHOO_DAILY_URL = (YAHOO_BASE + "/v8/finance/chart/"
                   "{sym}?interval=1d&range=6mo")
_EM_QUOTE_OFF_UNTIL = 0.0
_EM_TICK_OFF_UNTIL = 0.0
_EM_OFF_TTL = 60.0


# ---------------------------------------------------------------------------
# 行情源: 新浪批量(主) -> 腾讯(兜底); 东财用于量比/换手与港美股分笔
# ---------------------------------------------------------------------------

def sina_code(raw):
    """A股/港股/美股/指数统一转新浪代码: sh600519 / hk00700 / gb_aapl。"""
    c = classify_symbol(raw)
    if not c or not raw:
        return None
    tcode, _disp, mkt = c
    if mkt == "us":
        t = tcode[2:]
        for suf in (".OQ", ".N", ".A", ".O", ".PK", ".P"):
            if t.endswith(suf):
                t = t[:-len(suf)]
                break
        return "gb_" + t.lower().replace("-", ".")
    return tcode


def _parse_sina_block(code, body):
    p = body.split(",")
    if len(p) < 6:
        return None
    if code.startswith("gb_"):
        price = to_float(p[1])
        if price is None:
            return None
        pct = to_float(p[2])
        change = to_float(p[4])
        prev = to_float(p[26]) if len(p) > 26 else None
        if prev is None and pct not in (None, -100.0):
            prev = price / (1 + pct / 100.0)
        return {
            "name": p[0].strip(), "qt_code": code[3:].upper(),
            "price": price, "change": change, "pct": pct,
            "open": to_float(p[5]), "high": to_float(p[6]), "low": to_float(p[7]),
            "prev_close": prev, "volume": to_float(p[10], 0),
            "time": (p[3] or "").strip()[11:19] or time.strftime("%H:%M:%S"),
            "source": "sina",
        }
    if code.startswith("hk"):
        price = to_float(p[6])
        prev = to_float(p[3])
        if price is None:
            return None
        return {
            "name": p[1].strip() or p[0].strip(), "qt_code": code[2:],
            "price": price, "change": to_float(p[7]), "pct": to_float(p[8]),
            "open": to_float(p[2]),
            "high": to_float(p[4]), "low": to_float(p[5]),
            "prev_close": prev, "volume": to_float(p[12], 0),
            "amount": to_float(p[11], 0),
            "time": (p[18] if len(p) > 18 else "").strip() or time.strftime("%H:%M:%S"),
            "source": "sina",
        }
    # A股 / 指数: 0名称 1开 2昨收 3现价 4高 5低 8成交量(股) 9成交额 30日期 31时间
    price = to_float(p[3])
    prev = to_float(p[2])
    if price is None:
        return None
    vol = to_float(p[8], 0)
    return {
        "name": p[0].strip(), "qt_code": code[2:],
        "price": price,
        "change": round(price - prev, 3) if prev else None,
        "pct": round((price - prev) / prev * 100, 2) if prev else None,
        "open": to_float(p[1]),
        "high": to_float(p[4]), "low": to_float(p[5]),
        "prev_close": prev,
        "volume": (vol or 0) / 100.0,
        "amount": to_float(p[9], 0),
        "time": (p[31] if len(p) > 31 else "").strip() or time.strftime("%H:%M:%S"),
        "source": "sina",
    }


def _fetch_sina_quotes(codes):
    out = {}
    for i in range(0, len(codes), 40):
        chunk = codes[i:i + 40]
        try:
            raw = _http(SINA_HQ_URL.format(codes=",".join(chunk)), SINA_HDR, timeout=6)
            text = raw.decode("gbk", "replace")
        except Exception:
            continue
        for line in text.split(";"):
            line = line.strip()
            if not line.startswith("var hq_str_"):
                continue
            head, _, rest = line.partition("=")
            code = head[len("var hq_str_"):].strip()
            if '"' not in rest:
                continue
            body = rest.split('"')[1]
            if not body:
                continue
            q = _parse_sina_block(code, body)
            if q:
                out[code] = q
    return out


def fetch_quotes_auto(items):
    """items = [(key, sina_code, tcode)]; 新浪整批 -> 腾讯补齐缺失。"""
    sina_codes = {}
    for key, scode, _tcode in items:
        if scode:
            sina_codes[scode] = key
    sina_rows = _fetch_sina_quotes(list(sina_codes)) if sina_codes else {}
    out = {}
    for scode, q in sina_rows.items():
        key = sina_codes.get(scode)
        if key:
            out[key] = q
    missing = [(k, t) for k, _s, t in items if k not in out]
    fallback = {"tencent": 0, "yahoo": 0, "eastmoney": 0}

    def fill(it):
        key, tcode = it
        q = fetch_yahoo_quote(tcode[2:]) if tcode.startswith("us") else None
        if not q:
            q = fetch_tencent_quote(tcode)
        if not q and tcode.startswith("us"):
            q = fetch_em_us_quote(tcode[2:])
        return key, q, (q or {}).get("source", "")

    if missing:
        with ThreadPoolExecutor(max_workers=min(8, len(missing))) as ex:
            for key, q, src in ex.map(fill, missing):
                if q:
                    out[key] = q
                    if src in fallback:
                        fallback[src] += 1
    # 腾讯也没补上的 A/ETF/港股/美股再用东财批量快照兜底
    still = [(k, t) for k, _s, t in items if k not in out]
    if still:
        try:
            em_items = [(k, em_quote_candidates(t)) for k, t in still]
            for k, q in fetch_em_quotes(em_items).items():
                out[k] = q
                fallback["eastmoney"] += 1
        except Exception:
            pass
    return out, {"sina": len(out) - sum(fallback.values()), **fallback}


# 运行错误日志(排查界面/线程异常; 零依赖)
LOG_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "stock_monitor.log")


def _file_logger(name, filename, max_bytes=2 * 1024 * 1024, backups=3):
    lg = logging.getLogger(name)
    lg.setLevel(logging.INFO)
    lg.propagate = False
    if not lg.handlers:
        try:
            h = logging.handlers.RotatingFileHandler(
                filename, maxBytes=max_bytes, backupCount=backups,
                encoding="utf-8")
            h.setFormatter(logging.Formatter("%(asctime)s %(levelname)s %(message)s"))
            lg.addHandler(h)
        except Exception:
            pass
    return lg


_LOG = _file_logger("fina", LOG_FILE)
# 币安操作日志单独落盘, 不在界面展示
BN_LOG_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "binance.log")
_BN_LOG = _file_logger("fina.binance", BN_LOG_FILE)
# 自选主力资金快照(批量请求, 5 秒内复用)
_FLOW_SNAP = {"ts": 0.0, "map": {}, "busy": False, "next": 0.0}
_FLOW_SNAP_TTL = 5.0
# 龙虎榜机构席位快照(收盘后更新, 30 分钟内复用)
_LHB_SNAP = {"ts": 0.0, "map": {}, "busy": False, "next": 0.0}
_LHB_SNAP_TTL = 1800.0
# 加密行情(境外源延迟高): 后台刷新, 1 秒轮询用缓存, 不阻塞主刷新
_CRYPTO_SNAP = {"ts": 0.0, "map": {}, "busy": False}
_CRYPTO_SNAP_TTL = 8.0
# 昨日指标(昨涨幅/连涨/量比)冷启动时后台补齐, 不阻塞 1 秒行情循环
_PREV_INFLIGHT = set()
_PREV_LOCK = threading.Lock()


def _log_thread_error(args):
    _LOG.error("线程未捕获异常", exc_info=(args.exc_type, args.exc_value,
                                           args.exc_traceback))


threading.excepthook = _log_thread_error

# 币安风格深色主题
BG_ROOT = "#0B0E11"
BG_PANEL = "#181A20"
BG_CARD = "#1E2329"
BG_HOVER = "#2B3139"
BORDER = "#2B3139"
FG_TEXT = "#EAECEF"
FG_MUTED = "#848E9C"
ACCENT = "#F0B90B"
ACCENT_HOVER = "#FCD535"

# 涨跌配色(默认红涨绿跌, 界面可切换; 币安红绿)
COLOR_UP_DEFAULT = "#F6465D"
COLOR_DOWN_DEFAULT = "#0ECB81"
COLOR_FLAT = "#848E9C"


# ---------------------------------------------------------------------------
# 基础工具
# ---------------------------------------------------------------------------

_PROXY_CHECK = {"ts": 0.0, "alive": None}
_DIRECT_OPENER = None
_HOST_OK_CACHE = {}


def _host_reachable(url, ttl=300.0):
    """快速判断海外源主机是否可达(1 秒 TCP 探测), 不可达时跳过以避免长超时。
    主域名不可达时检查备用镜像域名, 任一可达即继续尝试。"""
    host = urllib.parse.urlsplit(url).hostname
    if not host:
        return False
    hosts = [host]
    if factor_engine is not None and hasattr(factor_engine, "_expand_alias_urls"):
        try:
            for u in factor_engine._expand_alias_urls(url)[1:]:
                h = urllib.parse.urlsplit(u).hostname
                if h and h not in hosts:
                    hosts.append(h)
        except Exception:
            pass
    now = time.time()
    first_cache = None
    for i, h in enumerate(hosts):
        hit = _HOST_OK_CACHE.get(h)
        if hit and now - hit[0] < (ttl if hit[1] else 30.0):
            ok = hit[1]
        else:
            try:
                with socket.create_connection((h, 443), timeout=1.0):
                    ok = True
            except Exception:
                ok = False
            _HOST_OK_CACHE[h] = (now, ok)
        if i == 0:
            first_cache = ok
        if ok:
            return True
    _HOST_OK_CACHE[host] = (now, bool(first_cache))
    return bool(first_cache)


# 海外源熔断: TCP 能连通但 HTTP 403/超时的源, 失败后暂停 10 分钟
_INTL_STATE = {}
_INTL_TTL = 600.0
_INTL_FAIL_TTL = 120.0
_INTL_LOCK = threading.Lock()


def _intl_ok(name):
    with _INTL_LOCK:
        off = _INTL_STATE.get(name, 0.0)
        return time.time() >= off


def _intl_mark(name, ok):
    with _INTL_LOCK:
        _INTL_STATE[name] = 0.0 if ok else time.time() + _INTL_FAIL_TTL


# 海外源可用性探测: 访问一次小样本, 失败则本机视为不可用, 10 分钟内直接跳过
_OVERSEAS_STATE = {}
_OVERSEAS_PROBES = {
    "yahoo": YAHOO_BASE + "/v8/finance/chart/SPY?interval=1d&range=1d",
    "nasdaq": NASDAQ_SUMMARY_URL.format(sym="AAPL"),
    "sec": "https://data.sec.gov/api/xbrl/companyconcept/CIK0000320193/us-gaap/Revenues.json",
    "binance": "https://data-api.binance.vision/api/v3/ping",
    "okx": "https://www.okx.com/api/v5/public/time",
    "coinbase": COINBASE_API + "/time",
    "coingecko": "https://api.coingecko.com/api/v3/ping",
}


def _overseas_ok(name):
    now = time.time()
    hit = _OVERSEAS_STATE.get(name)
    if hit:
        # 可用状态缓存 10 分钟; 不可用只缓存 60 秒, 避免开机/联网瞬间误判后长期无数据
        if now - hit[0] < (600.0 if hit[1] else 60.0):
            return hit[1]
    url = _OVERSEAS_PROBES.get(name)
    ok = False
    if url:
        for _ in range(2):
            try:
                _http(url, UA, timeout=4)
                ok = True
                break
            except Exception:
                ok = False
    _OVERSEAS_STATE[name] = (now, ok)
    return ok


def _proxy_usable():
    """系统代理存在但进程未运行时返回 False, 改用直连。
    常见场景: Clash/V2Ray 关闭后 Windows 仍保留 127.0.0.1 代理设置,
    此时 urllib 会全部 ConnectionRefused, 而直连本身是通的。"""
    proxies = urllib.request.getproxies()
    p = proxies.get("https") or proxies.get("http")
    if not p:
        return True
    now = time.time()
    if _PROXY_CHECK["alive"] is not None and now - _PROXY_CHECK["ts"] < 30:
        return _PROXY_CHECK["alive"]
    alive = False
    try:
        hostport = p.split("://", 1)[-1].rstrip("/")
        host, _, port = hostport.partition(":")
        with socket.create_connection((host, int(port or 80)), timeout=0.8):
            alive = True
    except Exception:
        alive = False
    _PROXY_CHECK.update(ts=now, alive=alive)
    return alive


_DOMESTIC_HOSTS = ("eastmoney.com", "sinajs.cn", "sina.com.cn",
                   "gtimg.cn", "qq.com", "iwencai.com")


def _is_domestic(url):
    host = (urllib.parse.urlsplit(url).hostname or "").lower()
    return any(host == h or host.endswith("." + h) for h in _DOMESTIC_HOSTS)


def _http(url, headers, timeout=8):
    """GET 并自动在主/备用域名间切换(与 factor_engine 共用主机冷却表)。"""
    if factor_engine is not None and hasattr(factor_engine, "_http"):
        return factor_engine._http(url, headers, timeout)
    global _DIRECT_OPENER
    req = urllib.request.Request(url, headers=headers)
    if _is_domestic(url) or not _proxy_usable():
        # 国内直连: 复用 factor_engine 的线程本地 TLS 连接, 失败回退 urllib
        if factor_engine is not None and hasattr(factor_engine, "_keepalive_get"):
            try:
                return factor_engine._keepalive_get(url, headers, timeout)
            except Exception:
                pass
        if _DIRECT_OPENER is None:
            _DIRECT_OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with _DIRECT_OPENER.open(req, timeout=timeout) as r:
            data = r.read()
    else:
        with urllib.request.urlopen(req, timeout=timeout) as r:
            data = r.read()
    if factor_engine is not None and hasattr(factor_engine, "_maybe_gunzip"):
        return factor_engine._maybe_gunzip(data)
    return data


def _http_json(url, headers, timeout=8):
    """GET + JSON 解析; 返回 HTML/非 JSON 时继续尝试备用域名。"""
    if factor_engine is not None and hasattr(factor_engine, "_http_json"):
        return factor_engine._http_json(url, headers, timeout)
    return json.loads(_http(url, headers, timeout).decode("utf-8", "replace"))


def to_float(x, nd=2):
    """兼容数值或 "-" / 空串。"""
    if x is None:
        return None
    if isinstance(x, (int, float)):
        return round(float(x), nd)
    s = str(x).strip()
    if s in ("", "-", "--", "None", "null", "nan"):
        return None
    try:
        return round(float(s), nd)
    except (TypeError, ValueError):
        return None


def _raw_float(x, default=None):
    """不四舍五入的数值转换, 用于加密货币价格/数量。"""
    try:
        v = float(x)
        return v if math.isfinite(v) else default
    except (TypeError, ValueError):
        return default


def fmt_price(v):
    return "--" if v is None else f"{v:,.2f}"


def fmt_crypto_price(v):
    if v is None:
        return "--"
    try:
        v = float(v)
    except (TypeError, ValueError):
        return "--"
    a = abs(v)
    if a >= 1000:
        return f"{v:,.2f}"
    if a >= 1:
        return f"{v:,.3f}"
    if a >= 0.01:
        return f"{v:.4f}"
    if a >= 0.0001:
        return f"{v:.6f}"
    return f"{v:.8f}"


def fmt_crypto_qty(v):
    if v is None:
        return "--"
    try:
        v = float(v)
    except (TypeError, ValueError):
        return "--"
    a = abs(v)
    if a >= 1e6:
        return f"{v / 1e6:.2f}M"
    if a >= 1e3:
        return f"{v / 1e3:.2f}K"
    if a >= 1:
        return f"{v:,.3f}"
    return f"{v:.6f}"


def fmt_crypto_signed(v):
    if v is None:
        return "--"
    try:
        v = float(v)
    except (TypeError, ValueError):
        return "--"
    sign = "+" if v > 0 else ("-" if v < 0 else "")
    return sign + fmt_crypto_price(abs(v))


def fmt_signed(v):
    return "--" if v is None else f"{v:+,.2f}"


def fmt_pct(v):
    return "--" if v is None else f"{v:+.2f}%"


def fmt_pct_plain(v):
    return "--" if v is None else f"{v:.2f}%"


def fmt_vol(v):
    if v is None:
        return "--"
    v = float(v)
    if v >= 1e8:
        return f"{v / 1e8:.2f}亿"
    if v >= 1e4:
        return f"{v / 1e4:.2f}万"
    return f"{int(v):,}"


def fmt_amount(v):
    """成交额/市值: 亿元/万元。"""
    if v is None:
        return "--"
    v = float(v)
    if v >= 1e8:
        return f"{v / 1e8:.2f}亿"
    if v >= 1e4:
        return f"{v / 1e4:.2f}万"
    return f"{v:,.0f}"


def fmt_flow_amount(v):
    """主力净额: 带符号的 亿/万。"""
    if v is None:
        return "--"
    v = float(v)
    sign = "+" if v > 0 else ("-" if v < 0 else "")
    a = abs(v)
    if a >= 1e8:
        return f"{sign}{a / 1e8:.2f}亿"
    if a >= 1e4:
        return f"{sign}{a / 1e4:.1f}万"
    return f"{sign}{a:,.0f}"


# ---------------------------------------------------------------------------
# 腾讯行情解析(通用: 美股短格式 / A股港股指数长格式)
# ---------------------------------------------------------------------------

def parse_tencent(text):
    """解析 v_XXXX="...~..."。现价/昨收统一在 [3]/[4], 涨跌额与涨跌幅由二者计算;
    时间/最高/最低按字段数量区分(美股 30 字段为短格式, A股/港股/指数 >40 为长格式)。"""
    seg = text.split('"')[1]
    p = seg.split("~")
    if len(p) < 30:
        raise ValueError("腾讯返回字段不足")
    price = to_float(p[3])
    prev = to_float(p[4])
    change = round(price - prev, 2) if (price is not None and prev) else None
    pct = round((price - prev) / prev * 100, 2) if (price is not None and prev) else None
    long_fmt = len(p) > 40
    time_idx = 30 if long_fmt else 24
    high_idx = 33 if long_fmt else 27
    low_idx = 34 if long_fmt else 28
    ts = p[time_idx].strip()
    if ts.isdigit() and len(ts) == 14:   # A股紧凑时间 20260825152323 -> 可读格式
        ts = f"{ts[:4]}-{ts[4:6]}-{ts[6:8]} {ts[8:10]}:{ts[10:12]}:{ts[12:14]}"
    return {
        "name": p[1].strip(),
        "qt_code": p[2].strip(),       # 美股为带后缀完整代码(如 AAPL.OQ), 其余为数字代码
        "price": price,
        "change": change,
        "pct": pct,
        "open": to_float(p[5]),
        "high": to_float(p[high_idx]),
        "low": to_float(p[low_idx]),
        "prev_close": prev,
        "volume": to_float(p[6], 0),
        "time": ts,
    }


# ---------------------------------------------------------------------------
# 代码分类: 把用户输入映射为 (腾讯代码, 展示代码, 市场)
# ---------------------------------------------------------------------------

def classify_symbol(raw):
    s = (raw or "").strip().upper().replace(" ", "").replace("_", "")
    if not s:
        return None
    p2 = s[:2]
    # 显式前缀: sh600519 / sz000001 / bj430047 / hk00700 / usAAPL
    if p2 in ("SH", "SZ", "BJ") and len(s) == 8 and s[2:].isdigit():
        return p2.lower() + s[2:], s[2:], p2.lower()
    if p2 == "HK" and len(s) == 7 and s[2:].isdigit():
        return "hk" + s[2:], s[2:], "hk"
    if p2 == "US" and s[2:]:
        return "us" + s[2:], s[2:], "us"
    # 加密货币: CR:BTC / CR:BTCUSDT / 常见裸代码(BTC/ETH/SOL...)
    if s.startswith("CR:"):
        base = s[3:].replace("/", "").strip()
        if base.endswith("USDT"):
            base = base[:-4]
        if base:
            return "cr" + base + "USDT", base, "cr"
    if s in CRYPTO_SYMBOLS:
        return "cr" + s + "USDT", s, "cr"
    # 纯数字
    if s.isdigit():
        if len(s) == 5:
            return "hk" + s, s, "hk"          # 港股 5 位
        if len(s) == 6:
            c = s[0]
            if c in "569":
                return "sh" + s, s, "sh"      # 沪市股票/ETF/B股
            if c in "023":
                return "sz" + s, s, "sz"      # 深市
            if c in "48":
                return "bj" + s, s, "bj"      # 北交所
            return "sz" + s, s, "sz"
    # 字母(可含 . 或 -) -> 美股
    return "us" + s, s, "us"


# ---------------------------------------------------------------------------
# 行情源: 东方财富批量快照(主) + 腾讯(回退) + 分笔成交
# ---------------------------------------------------------------------------

def em_quote_candidates(raw):
    """代码 -> 东财 secid 候选。美股未知交易所, 同时尝试 NASDAQ/NYSE/AMEX。"""
    s = (raw or "").strip()
    if not s:
        return []
    if s in EM_INDEX_SECIDS:
        return [EM_INDEX_SECIDS[s]]
    c = classify_symbol(s)
    if not c:
        return []
    _tcode, disp, mkt = c
    if mkt == "sh":
        return ["1." + disp]
    if mkt in ("sz", "bj"):
        return ["0." + disp]
    if mkt == "hk":
        return ["116." + disp]
    if mkt == "us":
        out = [f"105.{disp}", f"106.{disp}", f"107.{disp}"]
        if "." in disp:
            alt = disp.replace(".", "-")
            out += [f"105.{alt}", f"106.{alt}", f"107.{alt}"]
        return out
    return []


def _fetch_em_quote_rows(secids):
    global _EM_QUOTE_OFF_UNTIL
    if time.time() < _EM_QUOTE_OFF_UNTIL:
        return {}
    rows = {}
    uniq = []
    seen = set()
    for s in secids:
        if s and s not in seen:
            seen.add(s)
            uniq.append(s)
    for i in range(0, len(uniq), 80):
        batch = uniq[i:i + 80]
        try:
            data = _http_json(EM_ULIST_URL.format(secids=",".join(batch)), EM_HDR, timeout=6)
        except Exception:
            _EM_QUOTE_OFF_UNTIL = time.time() + _EM_OFF_TTL
            break
        for row in (data.get("data") or {}).get("diff") or []:
            code = str(row.get("f12") or "")
            mkt = row.get("f13")
            if code:
                rows[f"{mkt}.{code}"] = row
    if rows:
        _EM_QUOTE_OFF_UNTIL = 0.0
    return rows


def _em_quote_from_row(row):
    price = to_float(row.get("f2"))
    if price is None:
        return None
    code = str(row.get("f12") or "")
    mkt = row.get("f13")
    suffix = EM_US_SUFFIX.get(mkt)
    qt_code = f"{code}.{suffix}" if suffix else code
    try:
        ts = time.strftime("%H:%M:%S", time.localtime(float(row.get("f124"))))
    except (TypeError, ValueError, OSError, OverflowError):
        ts = time.strftime("%H:%M:%S")
    return {
        "name": str(row.get("f14") or ""),
        "qt_code": qt_code,
        "price": price,
        "change": to_float(row.get("f4")),
        "pct": to_float(row.get("f3")),
        "open": to_float(row.get("f17")),
        "high": to_float(row.get("f15")),
        "low": to_float(row.get("f16")),
        "prev_close": to_float(row.get("f18")),
        "volume": to_float(row.get("f5"), 0),
        "amount": to_float(row.get("f6"), 0),
        "turnover": to_float(row.get("f8")),
        "volume_ratio": to_float(row.get("f10")),
        "time": ts,
        "source": "eastmoney",
    }


def fetch_em_quotes(items):
    """items = [(key, [secid...]), ...] -> {key: quote}"""
    secids = []
    for _key, cands in items:
        secids.extend(cands)
    rows = _fetch_em_quote_rows(secids)
    out = {}
    for key, cands in items:
        for secid in cands:
            row = rows.get(secid)
            if row:
                q = _em_quote_from_row(row)
                if q:
                    out[key] = q
                    break
    return out


def fetch_tencent_batch(tcodes):
    """腾讯批量报价: tcodes 形如 ['usAAPL','usMSFT']。"""
    out = {}
    uniq = list(dict.fromkeys(t for t in tcodes if t))
    for i in range(0, len(uniq), 50):
        chunk = uniq[i:i + 50]
        try:
            raw = _http("https://qt.gtimg.cn/q=" + ",".join(chunk), UA,
                        timeout=8).decode("gbk", "replace")
        except Exception:
            continue
        for line in raw.split(";"):
            line = line.strip()
            if not line.startswith("v_") or '"' not in line:
                continue
            try:
                q = parse_tencent(line)
            except Exception:
                continue
            code = line[2:line.find("=")].strip()
            out[code] = q
    return out


def fetch_tencent_quote(tcode):
    try:
        raw = _http("https://qt.gtimg.cn/q=" + tcode, UA).decode("gbk", "replace")
        q = parse_tencent(raw)
        q["source"] = "tencent"
        return q
    except Exception:
        return None


def _crypto_pair(raw):
    c = classify_symbol(raw)
    if not c or c[2] != "cr":
        return None
    return c[0][2:]          # crBTCUSDT -> BTCUSDT


def _utc_date(ms):
    return time.strftime("%Y-%m-%d", time.gmtime(float(ms) / 1000.0))


def _coinbase_prod(pair):
    """BTCUSDT -> BTC-USD; 稳定币/无法映射返回 None。"""
    p = str(pair or "").upper()
    for suf in ("USDT", "USDC", "USD"):
        if p.endswith(suf) and len(p) > len(suf):
            base = p[:-len(suf)]
            if base in CRYPTO_STABLE or base in ("USDT", "USD"):
                return None
            return base + "-USD"
    return None


def _coinbase_stats_map(pairs):
    """并发取 Coinbase 24h stats: {pair: stats dict}。"""
    prods = {p: _coinbase_prod(p) for p in pairs}
    todo = [(p, prod) for p, prod in prods.items() if prod]
    out = {}
    if not todo or not _overseas_ok("coinbase"):
        return out

    def one(item):
        p, prod = item
        try:
            st = _http_json(COINBASE_STATS_URL.format(prod=prod), UA, timeout=8)
            return p, st if isinstance(st, dict) else None
        except Exception:
            return p, None

    with ThreadPoolExecutor(max_workers=min(6, len(todo))) as ex:
        for p, st in ex.map(one, todo):
            if st:
                out[p] = st
    return out


def _coingecko_rows():
    """CoinGecko 市值榜前 100(USD), 失败返回 []; 5 分钟内复用。"""
    if not _overseas_ok("coingecko"):
        return []
    hit = _COINGECKO_CACHE.get("rows")
    if hit and time.time() - hit[0] < 300:
        return hit[1]
    try:
        arr = _http_json(COINGECKO_MARKETS_URL, UA, timeout=10)
    except Exception:
        arr = []
    rows = arr if isinstance(arr, list) else []
    if rows:
        _COINGECKO_CACHE["rows"] = (time.time(), rows)
    return rows


_COINGECKO_CACHE = {}


def _coingecko_quote_map():
    out = {}
    for row in _coingecko_rows():
        if not isinstance(row, dict):
            continue
        sym = str(row.get("symbol") or "").upper()
        if sym and sym not in out:
            out[sym] = row
    return out


def _crypto_quote_from_binance(row, raw):
    price = _raw_float(row.get("lastPrice"))
    if price is None:
        return None
    pair = str(row.get("symbol") or "")
    return {
        "name": pair[:-4] if pair.endswith("USDT") else pair,
        "qt_code": pair,
        "price": price,
        "change": _raw_float(row.get("priceChange")),
        "pct": _raw_float(row.get("priceChangePercent")),
        "open": _raw_float(row.get("openPrice")),
        "high": _raw_float(row.get("highPrice")),
        "low": _raw_float(row.get("lowPrice")),
        "prev_close": _raw_float(row.get("openPrice")),
        "volume": _raw_float(row.get("volume"), 0),
        "amount": _raw_float(row.get("quoteVolume"), 0),
        "time": time.strftime("%H:%M:%S", time.localtime(float(row.get("closeTime") or 0) / 1000.0)),
        "source": "binance",
    }


def fetch_crypto_quotes(raw_symbols):
    """Binance 24h ticker 批量; 缺失项用 OKX 补齐。"""
    pairs = {}
    for raw in raw_symbols:
        pair = _crypto_pair(raw)
        if pair:
            pairs[pair] = raw
    out = {}
    if not pairs:
        return out, "binance"
    if _overseas_ok("binance"):
        try:
            sym_json = urllib.parse.quote(json.dumps(list(pairs), separators=(",", ":")))
            arr = _http_json(BINANCE_TICKER_URL.format(symbols=sym_json), UA, timeout=8)
            for row in arr if isinstance(arr, list) else []:
                pair = str(row.get("symbol") or "")
                source_raw = pairs.get(pair)
                if not source_raw:
                    continue
                q = _crypto_quote_from_binance(row, source_raw)
                if q:
                    out[source_raw] = q
        except Exception:
            pass
    missing = [p for p, raw in pairs.items() if raw not in out]
    if missing and _overseas_ok("okx"):
        try:
            data = _http_json(OKX_TICKERS_URL, UA, timeout=8)
            okx = {}
            for row in (data.get("data") or []):
                inst = str(row.get("instId") or "")
                if inst.endswith("-USDT"):
                    okx[inst.replace("-", "")] = row
            for pair in missing:
                row = okx.get(pair)
                if not row:
                    continue
                last = _raw_float(row.get("last"))
                open24 = _raw_float(row.get("open24h"))
                if last is None:
                    continue
                change = (last - open24) if open24 not in (None, 0) else None
                pct = (change / open24 * 100.0) if open24 else None
                base = pair[:-4] if pair.endswith("USDT") else pair
                out[pairs[pair]] = {
                    "name": base, "qt_code": pair,
                    "price": last, "change": change, "pct": pct,
                    "open": open24,
                    "high": _raw_float(row.get("high24h")),
                    "low": _raw_float(row.get("low24h")),
                    "prev_close": open24,
                    "volume": _raw_float(row.get("vol24h"), 0),
                    "amount": _raw_float(row.get("volCcy24h"), 0),
                    "time": time.strftime("%H:%M:%S", time.localtime(float(row.get("ts") or 0) / 1000.0)),
                    "source": "okx",
                }
        except Exception:
            pass
    # 第三备用: Coinbase Exchange 24h stats(USD)
    missing = [p for p, raw in pairs.items() if raw not in out]
    if missing:
        stats = _coinbase_stats_map(missing)
        for pair in missing:
            st = stats.get(pair)
            if not st:
                continue
            last = _raw_float(st.get("last"))
            open24 = _raw_float(st.get("open"))
            if last is None or last <= 0:
                continue
            change = (last - open24) if open24 not in (None, 0) else None
            pct = (change / open24 * 100.0) if open24 else None
            vol = _raw_float(st.get("volume"), 0) or 0
            base = pair[:-4] if pair.endswith("USDT") else pair
            out[pairs[pair]] = {
                "name": base, "qt_code": pair,
                "price": last, "change": change, "pct": pct,
                "open": open24,
                "high": _raw_float(st.get("high")),
                "low": _raw_float(st.get("low")),
                "prev_close": open24,
                "volume": vol,
                "amount": (vol * last) if vol and last else None,
                "time": time.strftime("%H:%M:%S"),
                "source": "coinbase",
            }
    # 第四备用: CoinGecko 市值榜(USD)
    missing = [p for p, raw in pairs.items() if raw not in out]
    if missing:
        cg = _coingecko_quote_map()
        for pair in missing:
            base = pair[:-4] if pair.endswith("USDT") else pair
            row = cg.get(base.upper())
            if not row:
                continue
            last = _raw_float(row.get("current_price"))
            if last is None or last <= 0:
                continue
            chg = _raw_float(row.get("price_change_24h"))
            pct = _raw_float(row.get("price_change_percentage_24h"))
            open24 = _raw_float(row.get("open"))
            if open24 is None and chg is not None:
                open24 = last - chg
            if open24 is None and pct not in (None, -100.0):
                open24 = last / (1.0 + pct / 100.0)
            out[pairs[pair]] = {
                "name": str(row.get("name") or base), "qt_code": pair,
                "price": last, "change": chg, "pct": pct,
                "open": open24,
                "high": _raw_float(row.get("high_24h")),
                "low": _raw_float(row.get("low_24h")),
                "prev_close": open24,
                "volume": None,
                "amount": _raw_float(row.get("total_volume")),
                "time": time.strftime("%H:%M:%S"),
                "source": "coingecko",
            }
    return out, "binance"


def fetch_crypto_bars(pair, n=320):
    """Binance 日K(UTC); 失败回退 OKX -> Coinbase。去掉当日未收盘 bar。"""
    today = time.strftime("%Y-%m-%d", time.gmtime())
    if _overseas_ok("binance"):
        try:
            arr = _http_json(BINANCE_KLINES_URL.format(sym=pair, n=n), UA, timeout=8)
            bars = []
            for k in arr if isinstance(arr, list) else []:
                if not isinstance(k, (list, tuple)) or len(k) < 6:
                    continue
                bars.append({
                    "date": _utc_date(k[0]),
                    "open": _raw_float(k[1]), "high": _raw_float(k[2]),
                    "low": _raw_float(k[3]), "close": _raw_float(k[4]),
                    "volume": _raw_float(k[5], 0),
                })
            bars = [b for b in bars if b["close"] is not None and b["date"] <= today]
            if bars and bars[-1]["date"] == today:
                bars = bars[:-1]          # 当日 UTC 日K未收盘
            if bars:
                return bars
        except Exception:
            pass
    if _overseas_ok("okx"):
        try:
            inst = pair[:-4] + "-USDT" if pair.endswith("USDT") else pair
            data = _http_json(OKX_CANDLES_URL.format(inst=inst, n=n), UA, timeout=8)
            bars = []
            for k in (data.get("data") or []):
                if len(k) < 6:
                    continue
                bars.append({
                    "date": _utc_date(k[0]),
                    "open": _raw_float(k[1]), "high": _raw_float(k[2]),
                    "low": _raw_float(k[3]), "close": _raw_float(k[4]),
                    "volume": _raw_float(k[5], 0),
                })
            bars.sort(key=lambda b: b["date"])
            bars = [b for b in bars if b["close"] is not None and b["date"] <= today]
            if bars and bars[-1]["date"] == today:
                bars = bars[:-1]
            if bars:
                return bars
        except Exception:
            pass
    # 第三备用: Coinbase Exchange 公共日K(USD 计价)
    prod = _coinbase_prod(pair)
    if prod and _overseas_ok("coinbase"):
        try:
            arr = _http_json(COINBASE_CANDLES_URL.format(prod=prod), UA, timeout=8)
            bars = []
            for k in arr if isinstance(arr, list) else []:
                # Coinbase K线: [ts, low, high, open, close, volume]
                if not isinstance(k, (list, tuple)) or len(k) < 6:
                    continue
                close = _raw_float(k[4])
                op = _raw_float(k[3])
                if close is None or op is None or close <= 0:
                    continue
                bars.append({"date": _utc_date(float(k[0]) * 1000.0),
                             "open": op, "high": _raw_float(k[2]),
                             "low": _raw_float(k[1]), "close": close,
                             "volume": _raw_float(k[5], 0)})
            bars.sort(key=lambda b: b["date"])
            bars = [b for b in bars if b["date"] <= today]
            if bars and bars[-1]["date"] == today:
                bars = bars[:-1]
            if bars:
                return bars[-n:]
        except Exception:
            pass
    return []


def fetch_crypto_trades(pair, n=50):
    if _overseas_ok("binance"):
        try:
            arr = _http_json(BINANCE_TRADES_URL.format(sym=pair, n=max(20, min(100, n))),
                             UA, timeout=8)
            rows = []
            for i, t in enumerate(arr if isinstance(arr, list) else []):
                price = _raw_float(t.get("price"))
                if price is None:
                    continue
                maker = bool(t.get("isBuyerMaker"))
                rows.append({
                    "index": i,
                    "time": time.strftime("%H:%M:%S",
                                          time.localtime(float(t.get("time") or 0) / 1000.0)),
                    "price": price,
                    "volume": _raw_float(t.get("qty"), 0),
                    "amount": _raw_float(t.get("quoteQty"), 0),
                    "direction": "卖" if maker else "买",
                })
            if rows:
                return rows
        except Exception:
            pass
    if _overseas_ok("okx"):
        try:
            inst = pair[:-4] + "-USDT" if pair.endswith("USDT") else pair
            data = _http_json(OKX_TRADES_URL.format(inst=inst, n=max(20, min(100, n))),
                              UA, timeout=8)
            rows = []
            for i, t in enumerate(data.get("data") or []):
                price = _raw_float(t.get("px"))
                if price is None:
                    continue
                rows.append({
                    "index": i,
                    "time": time.strftime("%H:%M:%S",
                                          time.localtime(float(t.get("ts") or 0) / 1000.0)),
                    "price": price,
                    "volume": _raw_float(t.get("sz"), 0),
                    "amount": None,
                    "direction": "买" if str(t.get("side")) == "buy" else "卖",
                })
            if rows:
                return rows
        except Exception:
            pass
    # 第三备用: Coinbase Exchange 逐笔(USD)
    prod = _coinbase_prod(pair)
    if prod and _overseas_ok("coinbase"):
        try:
            arr = _http_json(COINBASE_TRADES_URL.format(prod=prod,
                                n=max(20, min(100, n))), UA, timeout=8)
            rows = []
            # Coinbase 返回新->旧; 反转成旧->新与 Binance/OKX 一致
            for i, t in enumerate(reversed(arr if isinstance(arr, list) else [])):
                price = _raw_float(t.get("price"))
                if price is None:
                    continue
                tstr = str(t.get("time") or "")
                try:
                    epoch = calendar.timegm(time.strptime(tstr[:19], "%Y-%m-%dT%H:%M:%S"))
                    hms = time.strftime("%H:%M:%S", time.localtime(epoch))
                except Exception:
                    hms = tstr[11:19]
                side = str(t.get("side") or "").lower()
                # Coinbase side 为挂单方方向: 挂单买=主动卖, 挂单卖=主动买
                direction = "卖" if side == "buy" else ("买" if side == "sell" else "中性")
                rows.append({
                    "index": i,
                    "time": hms,
                    "price": price,
                    "volume": _raw_float(t.get("size"), 0),
                    "amount": None,
                    "direction": direction,
                })
            if rows:
                return rows
        except Exception:
            pass
    return []


def _us_ticker(raw):
    c = classify_symbol(raw)
    if not c or c[2] != "us":
        return None
    disp = c[1]
    for suf in (".OQ", ".N", ".A"):
        if disp.endswith(suf):
            disp = disp[:-3]
            break
    return disp


def _money(v):
    s = str(v or "").replace("$", "").replace(",", "").replace("%", "").strip()
    if s in ("", "N/A", "--", "-", "None"):
        return None
    try:
        return float(s)
    except (TypeError, ValueError):
        return None


def _split_52(v):
    parts = str(v or "").replace("$", "").replace(",", "").split("/")
    if len(parts) < 2:
        return None, None
    try:
        return float(parts[1]), float(parts[0])   # low, high
    except (TypeError, ValueError):
        return None, None


_US_QT_CACHE = {}


def _us_tencent_code(symbol):
    if not symbol.startswith("us"):
        return symbol
    disp = symbol[2:]
    if any(disp.endswith(x) for x in (".OQ", ".N", ".A")):
        return symbol
    hit = _US_QT_CACHE.get(disp)
    if hit:
        return "us" + hit
    q = fetch_tencent_quote("us" + disp)
    code = (q or {}).get("qt_code") or ""
    if "." in code:
        _US_QT_CACHE[disp] = code
        return "us" + code
    return symbol


_NASDAQ_SUMMARY_CACHE = {}
_NASDAQ_HIST_CACHE = {}
_YAHOO_NEWS_CACHE = {}


def fetch_nasdaq_summary(sym):
    sym = (sym or "").upper()
    if (not sym or not _host_reachable(NASDAQ_SUMMARY_URL)
            or not _intl_ok("nasdaq") or not _overseas_ok("nasdaq")):
        return {}
    hit = _NASDAQ_SUMMARY_CACHE.get(sym)
    if hit and time.time() - hit[0] < 300:
        return hit[1]
    try:
        hdr = {"User-Agent": UA["User-Agent"], "Referer": "https://www.nasdaq.com/",
               "Accept": "application/json, text/plain, */*"}
        sd = (_http_json(NASDAQ_SUMMARY_URL.format(sym=sym), hdr, timeout=8).get("data") or {}).get("summaryData") or {}
        low52, high52 = _split_52((sd.get("FiftTwoWeekHighLow") or {}).get("value"))
        out = {
            "sector": (sd.get("Sector") or {}).get("value"),
            "industry": (sd.get("Industry") or {}).get("value"),
            "mktcap": _money((sd.get("MarketCap") or {}).get("value")),
            "high52": high52, "low52": low52,
            "avg_volume": _money((sd.get("AverageVolume") or {}).get("value")),
            "one_year_target": _money((sd.get("OneYrTarget") or {}).get("value")),
            "prev_close": _money((sd.get("PreviousClose") or {}).get("value")),
            "dividend": _money((sd.get("AnnualizedDividend") or {}).get("value")),
            "yield": _money((sd.get("Yield") or {}).get("value")),
            "source": "nasdaq",
        }
        _NASDAQ_SUMMARY_CACHE[sym] = (time.time(), out)
        _intl_mark("nasdaq", True)
        return out
    except Exception:
        _intl_mark("nasdaq", False)
        return {}


def fetch_nasdaq_daily(sym, n=120):
    sym = (sym or "").upper()
    if (not sym or not _host_reachable(NASDAQ_HIST_URL)
            or not _intl_ok("nasdaq") or not _overseas_ok("nasdaq")):
        return []
    hit = _NASDAQ_HIST_CACHE.get(sym)
    if hit and time.time() - hit[0] < 300:
        return hit[1][-n:]
    try:
        fromdate = time.strftime("%Y-%m-%d",
                                 time.localtime(time.time() - max(60, n * 2) * 86400))
        hdr = {"User-Agent": UA["User-Agent"], "Referer": "https://www.nasdaq.com/",
               "Accept": "application/json, text/plain, */*"}
        rows = (((_http_json(NASDAQ_HIST_URL.format(sym=sym, fromdate=fromdate, n=n), hdr, timeout=8).get("data") or {})
                 .get("tradesTable") or {}).get("rows") or [])
        bars = []
        for r in rows:
            try:
                dt = time.strptime(str(r.get("date") or ""), "%m/%d/%Y")
                date = time.strftime("%Y-%m-%d", dt)
            except Exception:
                continue
            c = _money(r.get("close"))
            if c is None:
                continue
            bars.append({"date": date, "open": _money(r.get("open")),
                         "close": c, "high": _money(r.get("high")),
                         "low": _money(r.get("low")),
                         "volume": _money(r.get("volume")) or 0})
        bars.sort(key=lambda b: b["date"])
        _NASDAQ_HIST_CACHE[sym] = (time.time(), bars)
        _intl_mark("nasdaq", True)
        return bars[-n:]
    except Exception:
        _intl_mark("nasdaq", False)
        return []


def fetch_yahoo_news(sym, n=6):
    sym = (sym or "").upper()
    if (not sym or not _host_reachable(YAHOO_SEARCH_URL)
            or not _intl_ok("yahoo") or not _overseas_ok("yahoo")):
        return []
    hit = _YAHOO_NEWS_CACHE.get(sym)
    if hit and time.time() - hit[0] < 300:
        return hit[1][:n]
    try:
        data = _http_json(YAHOO_SEARCH_URL.format(sym=sym, n=max(3, n)), UA, timeout=10)
        out = []
        for it in data.get("news") or []:
            ts = it.get("providerPublishTime")
            t = time.strftime("%m-%d %H:%M", time.localtime(float(ts))) if ts else ""
            title = str(it.get("title") or "")
            out.append({"time": t, "title": title,
                        "url": it.get("link") or "",
                        "publisher": str(it.get("publisher") or ""),
                        "impact": classify_announcement(title)})
        _YAHOO_NEWS_CACHE[sym] = (time.time(), out)
        _intl_mark("yahoo", True)
        return out[:n]
    except Exception:
        _intl_mark("yahoo", False)
        return []


def fetch_yahoo_quote(sym):
    sym = (sym or "").upper().replace(".OQ", "").replace(".N", "").replace(".A", "")
    sym = sym.replace(".", "-")
    if (not _host_reachable(YAHOO_CHART_URL)
            or not _intl_ok("yahoo") or not _overseas_ok("yahoo")):
        return None
    try:
        res = ((_http_json(YAHOO_CHART_URL.format(sym=sym), UA, timeout=8).get("chart") or {})
               .get("result") or [])
        if not res:
            return None
        meta = res[0].get("meta") or {}
        price = _raw_float(meta.get("regularMarketPrice"))
        prev = _raw_float(meta.get("previousClose") or meta.get("chartPreviousClose"))
        if price is None:
            return None
        ts = meta.get("regularMarketTime")
        out = {
            "name": meta.get("longName") or meta.get("shortName") or sym,
            "qt_code": sym, "price": price,
            "change": (price - prev) if prev else None,
            "pct": ((price / prev - 1) * 100) if prev else None,
            "open": None,
            "high": _raw_float(meta.get("regularMarketDayHigh")),
            "low": _raw_float(meta.get("regularMarketDayLow")),
            "prev_close": prev,
            "volume": _raw_float(meta.get("regularMarketVolume"), 0),
            "time": time.strftime("%H:%M:%S", time.localtime(float(ts))) if ts else "",
            "source": "yahoo",
        }
        _intl_mark("yahoo", True)
        return out
    except Exception:
        _intl_mark("yahoo", False)
        return None


_EM_US_DETAIL_CACHE = {}
_EM_US_SECID_CACHE = {}
_EM_US_QUOTE_CACHE = {}
EM_US_DETAIL_URL = ("https://push2.eastmoney.com/api/qt/stock/get?secid={secid}"
                    "&ut=" + EM_UT +
                    "&fields=f43,f57,f58,f60,f84,f85,f116,f117,f127,f162,f167,"
                    "f168,f169,f170,f174,f175,f100")


def _em_us_secid(code):
    """美股代码 -> 东财 secid; 依次尝试纳斯达克/纽交所/美交所。"""
    raw = str(code or "").upper().replace(".", "_")
    sid = _EM_US_SECID_CACHE.get(raw)
    if sid:
        try:
            data = _http_json(EM_US_DETAIL_URL.format(secid=sid), EM_HDR, timeout=5).get("data") or {}
            if data.get("f57"):
                return sid, data
        except Exception:
            pass
    for mkt in (105, 106, 107):
        secid = f"{mkt}.{raw}"
        try:
            data = _http_json(EM_US_DETAIL_URL.format(secid=secid), EM_HDR, timeout=5).get("data") or {}
            if data.get("f57"):
                _EM_US_SECID_CACHE[raw] = secid
                return secid, data
        except Exception:
            continue
    return None, {}


def fetch_em_us_quote(code):
    """东方财富美股快照(国内直连), 用于腾讯/海外源不可达时的自选行情。"""
    key = str(code or "").upper()
    hit = _EM_US_QUOTE_CACHE.get(key)
    if hit and time.time() - hit[0] < 10:
        return dict(hit[1])
    _secid, d = _em_us_secid(key)
    if not d:
        return None

    def px(v):
        v = _raw_float(v)
        return v / 1000.0 if v is not None else None

    price = px(d.get("f43"))
    if price is None or price <= 0:
        return None
    pct = _raw_float(d.get("f170"))
    out = {
        "name": d.get("f58") or key,
        "qt_code": d.get("f57") or key,
        "price": price,
        "change": px(d.get("f169")),
        "pct": pct / 100.0 if pct is not None else None,
        "open": px(d.get("f46")),
        "high": px(d.get("f44")),
        "low": px(d.get("f45")),
        "prev_close": px(d.get("f60")),
        "volume": _raw_float(d.get("f47"), 0),
        "time": time.strftime("%H:%M:%S"),
        "source": "eastmoney",
    }
    _EM_US_QUOTE_CACHE[key] = (time.time(), dict(out))
    return out


def fetch_em_us_fundamentals(code):
    """东方财富美股基本面(国内直连), 作为 Nasdaq/SEC 不可达时的替代。"""
    code = (code or "").upper()
    hit = _EM_US_DETAIL_CACHE.get(code)
    if hit and time.time() - hit[0] < 600:
        return hit[1]
    secid, d = _em_us_secid(code)
    if not secid:
        _EM_US_DETAIL_CACHE[code] = (time.time(), {})
        return {}

    def px(v):
        v = _raw_float(v)
        return v / 1000.0 if v else None

    pb = _raw_float(d.get("f167"))
    out = {
        "pb": pb / 100.0 if pb and pb > 0 else None,
        "mktcap": (_raw_float(d.get("f116")) or 0) / 1e8 or None,
        "turnover": (_raw_float(d.get("f168")) or 0) / 100.0 or None,
        "high52": px(d.get("f174")),
        "low52": px(d.get("f175")),
        "prev_close": px(d.get("f60")),
        "industry": (d.get("f127") or d.get("f100")
                     if (d.get("f127") or d.get("f100")) not in (None, "-") else None),
        "name": d.get("f58"),
        "secid": secid,
        "source": "eastmoney",
    }
    out = {k: v for k, v in out.items() if v is not None}
    _EM_US_DETAIL_CACHE[code] = (time.time(), out)
    return out


_SEC_CIK = None
_SEC_CIK_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "sec_tickers.json")
_SEC_FUND_CACHE = {}


def _sec_cik_map():
    global _SEC_CIK
    if _SEC_CIK is not None:
        return _SEC_CIK
    data = None
    try:
        with open(_SEC_CIK_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
    except Exception:
        if (not _host_reachable(SEC_TICKERS_URL)
                or not _intl_ok("sec") or not _overseas_ok("sec")):
            data = {}
        else:
            try:
                data = _http_json(SEC_TICKERS_URL, SEC_UA, timeout=20)
                with open(_SEC_CIK_FILE, "w", encoding="utf-8") as f:
                    json.dump(data, f, ensure_ascii=False, separators=(",", ":"))
            except Exception:
                data = {}
    out = {}
    for v in (data or {}).values():
        try:
            out[str(v.get("ticker") or "").upper()] = str(v.get("cik_str") or "").zfill(10)
        except Exception:
            pass
    _SEC_CIK = out
    return out


def _sec_annual(vals, unit):
    arr = [x for x in (vals.get(unit) or [])
           if x.get("form") in ("10-K", "10-K/A") and x.get("fp") == "FY"
           and x.get("val") is not None]
    arr.sort(key=lambda x: (x.get("end") or "", x.get("filed") or ""))
    uniq = {}
    for x in arr:
        uniq[x.get("end")] = x
    seq = [uniq[k] for k in sorted(uniq)]
    if not seq:
        return None, None
    return seq[-1], (seq[-2] if len(seq) >= 2 else None)


def _sec_concept(cik, tax, tag):
    if not _intl_ok("sec") or not _overseas_ok("sec"):
        return {}
    try:
        return _http_json(SEC_CONCEPT_URL.format(cik=cik, tax=tax, tag=tag),
                          SEC_UA, timeout=6).get("units") or {}
    except Exception:
        return {}


def fetch_sec_fundamentals(sym):
    sym = (sym or "").upper()
    if (not _host_reachable(SEC_CONCEPT_URL)
            or not _intl_ok("sec") or not _overseas_ok("sec")):
        return {}
    hit = _SEC_FUND_CACHE.get(sym)
    if hit and time.time() - hit[0] < 3600:
        return hit[1]
    cik = _sec_cik_map().get(sym)
    if not cik:
        return {}
    tags = [
        ("revenue", "us-gaap", "RevenueFromContractWithCustomerExcludingAssessedTax", "USD"),
        ("revenue_fb", "us-gaap", "Revenues", "USD"),
        ("net_income", "us-gaap", "NetIncomeLoss", "USD"),
        ("equity", "us-gaap", "StockholdersEquity", "USD"),
        ("eps", "us-gaap", "EarningsPerShareDiluted", "USD/shares"),
        ("shares", "dei", "EntityCommonStockSharesOutstanding", "shares"),
    ]
    got = {}
    with ThreadPoolExecutor(max_workers=6) as ex:
        futs = {k: ex.submit(_sec_concept, cik, tax, tag) for k, tax, tag, _u in tags}
        for k, _tax, _tag, _unit in tags:
            try:
                got[k] = futs[k].result()
            except Exception:
                got[k] = {}
    rev_last, rev_prev = _sec_annual(got["revenue"], "USD")
    if not rev_last:
        rev_last, rev_prev = _sec_annual(got["revenue_fb"], "USD")
    ni_last, _ni_prev = _sec_annual(got["net_income"], "USD")
    eq_last, _eq_prev = _sec_annual(got["equity"], "USD")
    eps_last, _eps_prev = _sec_annual(got["eps"], "USD/shares")
    sh_last, _sh_prev = _sec_annual(got["shares"], "shares")
    out = {}
    if rev_last:
        out["revenue"] = rev_last.get("val")
        out["revenue_asof"] = rev_last.get("end")
        if rev_prev and rev_prev.get("val"):
            out["revenue_growth"] = rev_last["val"] / rev_prev["val"] - 1
    if ni_last:
        out["net_income"] = ni_last.get("val")
    if eq_last:
        out["equity"] = eq_last.get("val")
    if eps_last:
        out["eps"] = eps_last.get("val")
    if sh_last:
        out["shares"] = sh_last.get("val")
    if out.get("net_income") and out.get("revenue"):
        out["net_margin"] = out["net_income"] / out["revenue"]
    if out.get("net_income") and out.get("equity"):
        out["roe"] = out["net_income"] / out["equity"]
    _SEC_FUND_CACHE[sym] = (time.time(), out)
    _intl_mark("sec", bool(got and any(got.values())))
    return out


def _fetch_em_ticks(secid, n=50):
    global _EM_TICK_OFF_UNTIL
    if time.time() < _EM_TICK_OFF_UNTIL:
        return []
    # 东财 pos 是分页位置: -50 附近为最近成交; 过大反而会落到早盘
    n = max(20, min(50, int(n)))
    try:
        data = _http_json(EM_DETAILS_URL.format(secid=secid, n=n), EM_HDR, timeout=6)
    except Exception:
        _EM_TICK_OFF_UNTIL = time.time() + _EM_OFF_TTL
        raise
    rows = []
    for line in (data.get("data") or {}).get("details") or []:
        p = str(line).split(",")
        if len(p) < 4:
            continue
        price = to_float(p[1])
        if price is None:
            continue
        bs = p[4].strip() if len(p) > 4 else ""
        rows.append({
            "time": p[0],
            "price": price,
            "volume": to_float(p[2]),
            "amount": to_float(p[3]),
            "direction": "买" if bs == "1" else ("卖" if bs == "2" else "中性"),
        })
    return rows


def _fetch_tencent_ticks_page(tcode, page):
    try:
        url = ("https://stock.gtimg.cn/data/index.php?appn=detail&action=data"
               f"&c={tcode}&p={page}")
        hdr = {"User-Agent": UA["User-Agent"], "Referer": "https://gu.qq.com/"}
        text = _http(url, hdr, timeout=6).decode("utf-8", "replace")
        a, b = text.find('"'), text.rfind('"')
        if a < 0 or b <= a:
            return []
        rows = []
        for item in text[a + 1:b].split("|"):
            p = item.split("/")
            if len(p) < 7:
                continue
            price = to_float(p[2])
            if price is None:
                continue
            rows.append({
                "index": int(p[0]) if p[0].isdigit() else 0,
                "time": p[1],
                "price": price,
                "volume": to_float(p[4]),
                "amount": to_float(p[5]),
                "direction": {"B": "买", "S": "卖"}.get(p[6].strip(), "中性"),
            })
        return rows
    except Exception:
        return []


_TICK_LAST_PAGE = {}


def _fetch_tencent_ticks(tcode):
    """腾讯分笔按页返回; 自动定位最后一页, 缓存页号避免重复扫描。"""
    known = _TICK_LAST_PAGE.get(tcode)
    if known is None:
        first = _fetch_tencent_ticks_page(tcode, 0)
        if not first:
            return []
        lo, hi = 0, 1
        while hi <= 256:
            rows = _fetch_tencent_ticks_page(tcode, hi)
            if not rows:
                break
            lo, hi = hi, hi * 2
        while lo + 1 < hi:
            mid = (lo + hi) // 2
            if _fetch_tencent_ticks_page(tcode, mid):
                lo = mid
            else:
                hi = mid
        known = lo
    else:
        while known < 512 and _fetch_tencent_ticks_page(tcode, known + 1):
            known += 1
    _TICK_LAST_PAGE[tcode] = known
    rows = []
    for pg in (known - 1, known):
        if pg >= 0:
            rows.extend(_fetch_tencent_ticks_page(tcode, pg))
    dedup = {r["index"]: r for r in rows}
    ordered = [dedup[k] for k in sorted(dedup)]
    return ordered[-140:]


TENCENT_MINUTE_URL = "https://web.ifzq.gtimg.cn/appstock/app/minute/query?code={code}"


def _fetch_tencent_minutes(code, n=60):
    """腾讯分时(1分钟线)兜底: 东财/腾讯逐笔都不可用时使用(支持 A股/港股/美股)。
    返回 [{index,time,price,volume,amount,direction}]; 成交量/额由累计值差分得到。"""
    c = classify_symbol(code)
    if not c or c[2] == "cr":
        return []
    tcode, disp, mkt = c
    if mkt == "us":
        tcode = "us" + (_us_ticker(code) or disp)
    try:
        data = _http_json(TENCENT_MINUTE_URL.format(code=tcode), KLINE_HDR, timeout=6)
        node = ((data.get("data") or {}).get(tcode) or {})
        arr = ((node.get("data") or {}).get("data")) or []
    except Exception:
        return []
    if not isinstance(arr, list) or len(arr) < 2:
        return []
    rows = []
    prev_cum = prev_price = prev_amt = None
    for i, line in enumerate(arr):
        p = str(line).split()
        if len(p) < 3:
            continue
        hhmm = p[0]
        price = _raw_float(p[1])
        cum = _raw_float(p[2])
        if price is None or cum is None or not hhmm.isdigit() or len(hhmm) < 4:
            continue
        vol = cum if prev_cum is None else max(0.0, cum - prev_cum)
        cum_amt = _raw_float(p[3]) if len(p) > 3 else None
        if cum_amt is not None:
            amt = cum_amt if prev_amt is None else max(0.0, cum_amt - prev_amt)
        else:
            amt = None
        direction = ("买" if prev_price is not None and price > prev_price
                     else ("卖" if prev_price is not None and price < prev_price
                           else "中性"))
        rows.append({"index": i, "time": hhmm[:2] + ":" + hhmm[2:4],
                     "price": price, "volume": round(vol, 2),
                     "amount": round(amt, 2) if amt is not None else None,
                     "direction": direction})
        prev_cum, prev_price = cum, price
        if cum_amt is not None:
            prev_amt = cum_amt
    return rows[-int(n):]


def fetch_ticks(code, n=50):
    c = classify_symbol(code)
    if c and c[2] == "cr":
        rows = fetch_crypto_trades(c[0][2:], n)
        if rows:
            return rows, "Binance"
    # A股逐笔优先用腾讯(稳定、字段清晰); 港股/美股用东财
    if c and c[2] in ("sh", "sz", "bj"):
        rows = _fetch_tencent_ticks(c[0])
        if rows:
            return rows, "腾讯"
    for secid in em_quote_candidates(code):
        try:
            rows = _fetch_em_ticks(secid, n)
            if rows:
                return rows, "东财"
        except Exception:
            continue
    if c:
        rows = _fetch_tencent_minutes(code, max(20, n))
        if rows:
            return rows, "腾讯分时"
        rows = _fetch_yahoo_minutes(code, max(20, n))
        if rows:
            return rows, "Yahoo分时"
    return [], ""


def _yahoo_symbol(code):
    c = classify_symbol(code)
    if not c:
        return None
    _tcode, disp, mkt = c
    if mkt == "us":
        # 腾讯后缀 .OQ/.N/.A 需先剥离; Yahoo 用 BRK-B 形式
        if "." in disp and disp.rsplit(".", 1)[-1] in ("OQ", "N", "A"):
            disp = disp.rsplit(".", 1)[0]
        return disp.replace(".", "-")
    if mkt == "hk":
        return disp.lstrip("0").zfill(4) + ".HK"
    if mkt == "sh":
        return disp + ".SS"
    if mkt == "sz":
        return disp + ".SZ"
    return None


def _fetch_yahoo_daily(symbol, n=12):
    """美股复用 factor_engine 的 Yahoo 日K(与因子选股同源); 港股用本地解析。"""
    tick = _us_ticker(symbol)
    if tick and factor_engine is not None:
        try:
            bars = factor_engine.fetch_us_bars(tick, max(int(n), 12))
            if bars:
                return [{"date": b[0], "open": b[1], "close": b[2],
                         "high": b[3], "low": b[4], "volume": b[5]}
                        for b in bars]
        except Exception:
            pass
    if (not _host_reachable(YAHOO_DAILY_URL)
            or not _intl_ok("yahoo") or not _overseas_ok("yahoo")):
        return []
    sym = _yahoo_symbol(symbol)
    if not sym:
        return []
    try:
        data = _http_json(YAHOO_DAILY_URL.format(sym=sym), UA, timeout=8)
        res = (data.get("chart") or {}).get("result") or []
        if not res:
            return []
        meta = res[0].get("meta") or {}
        ts = res[0].get("timestamp") or []
        quote = (res[0].get("indicators", {}).get("quote") or [{}])[0]
        closes = quote.get("close") or []
        opens = quote.get("open") or []
        highs = quote.get("high") or []
        lows = quote.get("low") or []
        vols = quote.get("volume") or []
        offset = int(meta.get("gmtoffset") or 0)
        bars = []
        for i, t in enumerate(ts):
            c = closes[i] if i < len(closes) else None
            if c is None:
                continue
            bars.append({
                "date": time.strftime("%Y-%m-%d", time.gmtime(float(t) + offset)),
                "open": opens[i] if i < len(opens) else None,
                "close": c,
                "high": highs[i] if i < len(highs) else None,
                "low": lows[i] if i < len(lows) else None,
                "volume": vols[i] if i < len(vols) else 0,
            })
        return bars[-n:]
    except Exception:
        return []


def _fetch_yahoo_minutes(code, n=60):
    """港股/美股逐笔不可得时的 1 分钟分时兜底。"""
    if (not _host_reachable(YAHOO_CHART_URL)
            or not _intl_ok("yahoo") or not _overseas_ok("yahoo")):
        return []
    sym = _yahoo_symbol(code)
    if not sym:
        return []
    try:
        data = _http_json(YAHOO_CHART_URL.format(sym=sym), UA, timeout=8)
        res = (data.get("chart") or {}).get("result") or []
        if not res:
            return []
        meta = res[0].get("meta") or {}
        ts = res[0].get("timestamp") or []
        quote = (res[0].get("indicators", {}).get("quote") or [{}])[0]
        closes = quote.get("close") or []
        vols = quote.get("volume") or []
        offset = int(meta.get("gmtoffset") or 0)
        rows = []
        prev = None
        for t, price, vol in zip(ts, closes, vols):
            if price is None:
                continue
            direction = ("买" if prev is not None and price > prev
                         else ("卖" if prev is not None and price < prev else "中性"))
            rows.append({
                "time": time.strftime("%H:%M", time.gmtime(float(t) + offset)),
                "price": float(price),
                "volume": vol,
                "direction": direction,
            })
            prev = price
        return rows[-n:]
    except Exception:
        return []


# ---------------------------------------------------------------------------
# 选股数据源: 新浪 A股全市场列表 + 腾讯量比
# ---------------------------------------------------------------------------

def sina_fetch_page(page=1, num=100):
    """新浪 A股全市场列表, 按涨跌幅降序, 返回 list[dict]。"""
    url = SINA_LIST_URL.format(page=page, num=num)
    data = _http_json(url, SINA_HDR, timeout=12)
    return data if isinstance(data, list) else []


def sina_fetch_candidates(min_gain):
    """并行分批翻页抓取 A股中涨幅 >= min_gain 的所有原始行(每批 10 页并发)。"""
    out = []
    for start in range(1, 61, 10):
        def fetch(pg):
            try:
                return sina_fetch_page(pg, 100)
            except Exception:
                return []
        with ThreadPoolExecutor(max_workers=10) as ex:
            batch = list(ex.map(fetch, range(start, start + 10)))
        stop = False
        for arr in batch:
            if not arr:
                stop = True
                break
            for r in arr:
                cp = to_float(r.get("changepercent"))
                if cp is None:
                    continue
                if cp < min_gain:
                    stop = True
                    break
                out.append(r)
            if stop:
                break
        if stop:
            break
    return out


def fetch_screen_universe(market="a", f_min=0.0, limit=800):
    """选股器统一股票池: a=A股, us=美股, etf=A股ETF。"""
    out = []
    if market == "us":
        if factor_engine is None:
            raise RuntimeError("factor_engine.py 不可用")
        # 与因子选股共用 Yahoo 美股池/报价, 两边价格与涨跌幅一致
        rows = factor_engine.fetch_us_universe(limit)
        for r in rows:
            out.append({
                "symbol": r.get("symbol"), "code": r.get("code"),
                "name": r.get("name") or r.get("code"),
                "price": r.get("price"),
                "pct": r.get("pct"),
                "amount": r.get("amount"),
                "volume": r.get("volume"),
                "turnover": r.get("hs"),
                "lb": r.get("lb"),
                "high": r.get("high"),
                "low": r.get("low"),
                "open": r.get("open"),
                "market_cap": r.get("market_cap"),
                "pe": r.get("pe"), "pb": r.get("pb"),
                "prev_close": r.get("prev_close"),
                "industry": r.get("industry") or r.get("sector") or "—",
                "market": "us",
            })
        return out
    if market == "etf":
        if factor_engine is None:
            raise RuntimeError("factor_engine.py 不可用")
        rows = factor_engine.fetch_sina_universe(
            limit, exclude_st=False, node="etf_hq_fund", market="etf")
        for r in rows:
            out.append({
                "symbol": r.get("symbol"), "code": r.get("code"),
                "name": r.get("name") or r.get("code"),
                "price": r.get("price"), "pct": r.get("pct"),
                "amount": r.get("amount"), "volume": r.get("volume"),
                "turnover": r.get("turnover"), "high": r.get("high"),
                "low": r.get("low"), "open": r.get("open"),
                "market_cap": None, "industry": "ETF", "market": "etf",
            })
        return out
    raw = sina_fetch_candidates(f_min)
    if not raw and factor_engine is not None and hasattr(factor_engine, "_fetch_em_universe"):
        # 新浪全市场列表不可用时用东财 clist 兜底
        try:
            for r in factor_engine._fetch_em_universe(max(limit, 300), exclude_st=False,
                                                      node="hs_a", market="a"):
                pct = to_float(r.get("pct"))
                if pct is not None and pct < f_min:
                    continue
                out.append({
                    "symbol": r.get("symbol"), "code": r.get("code"),
                    "name": r.get("name") or r.get("code"),
                    "price": to_float(r.get("price")), "pct": pct,
                    "amount": to_float(r.get("amount"), 0),
                    "volume": to_float(r.get("volume"), 0),
                    "turnover": to_float(r.get("turnover")),
                    "high": to_float(r.get("high")), "low": to_float(r.get("low")),
                    "open": to_float(r.get("open")),
                    "market_cap": r.get("mktcap"), "industry": "",
                    "market": "a",
                })
        except Exception:
            pass
    for r in raw:
        out.append({
            "symbol": r.get("symbol"), "code": r.get("code"),
            "name": r.get("name") or r.get("code"),
            "price": to_float(r.get("trade")), "pct": to_float(r.get("changepercent")),
            "amount": to_float(r.get("amount"), 0), "volume": to_float(r.get("volume"), 0),
            "turnover": to_float(r.get("turnoverratio")),
            "high": to_float(r.get("high")), "low": to_float(r.get("low")),
            "open": to_float(r.get("open")),
            "market_cap": None, "industry": "", "market": "a",
        })
    return out


_A_METRICS_CACHE = {}
_A_METRICS_TTL = 60.0


def fetch_a_metrics(symbol):
    """A股单只: 返回 (量比, 换手率)。带 60s TTL 缓存。symbol 形如 sh600519。
    腾讯行情(主) -> 东财 ulist(备用)。"""
    now = time.time()
    hit = _A_METRICS_CACHE.get(symbol)
    if hit and now - hit[0] < _A_METRICS_TTL:
        return hit[1], hit[2]
    try:
        raw = _http("https://qt.gtimg.cn/q=" + symbol, UA).decode("gbk", "replace")
        p = raw.split('"')[1].split("~")
        lb = to_float(p[49]) if len(p) > 49 else None
        hs = to_float(p[38]) if len(p) > 38 else None
        if lb is not None or hs is not None:
            _A_METRICS_CACHE[symbol] = (now, lb, hs)
            return lb, hs
    except Exception:
        pass
    # 腾讯不可用: 东财 ulist 的 f10(量比) / f8(换手率)
    # 东财批量行情刚熔断时跳过, 避免批量补齐时每个线程都去等超时
    if time.time() < _EM_QUOTE_OFF_UNTIL:
        return None, None
    try:
        cands = em_quote_candidates(symbol)
        if cands:
            data = _http_json(EM_ULIST_URL.format(secids=",".join(cands)),
                              EM_HDR, timeout=6)
            for row in (data.get("data") or {}).get("diff") or []:
                lb = to_float(row.get("f10"))
                hs = to_float(row.get("f8"))
                if lb is not None or hs is not None:
                    _A_METRICS_CACHE[symbol] = (now, lb, hs)
                    return lb, hs
    except Exception:
        pass
    return None, None


# ---------------------------------------------------------------------------
# 历史日K(腾讯 ifzq): 当日 vs 昨日 涨幅对比 + 时间序列因子
# ---------------------------------------------------------------------------

KLINE_URL = "https://web.ifzq.gtimg.cn/appstock/app/fqkline/get?param={sym},day,,,{n},qfq"
SINA_KLINE_URL = ("https://money.finance.sina.com.cn/quotes_service/api/json_v2.php/"
                  "CN_MarketData.getKLineData?symbol={sym}&scale=240&ma=no&datalen={n}")
KLINE_HDR = {"User-Agent": UA["User-Agent"], "Referer": "https://gu.qq.com/"}

_KLINE_CACHE = {}       # symbol -> 昨日指标 dict(当日有效)
_KLINE_CACHE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "kline_cache.json")
_KLINE_FAIL_TS = {}     # symbol -> 上次失败时间(负缓存, 避免反复重试打爆接口)
_KLINE_LOCK = threading.Lock()
_KLINE_FAIL_TTL = 600.0
_KLINE_TENCENT_OFF_UNTIL = 0.0
_KLINE_TENCENT_FAILS = 0
_KLINE_TEN_LOCK = threading.Lock()


def _kline_today_ref(mkt):
    """日K最后一根是否为「当日」bar 的参照日期。
    美股交易日比北京日期晚约1天(收盘在北京凌晨), 用本地日期-1天作参照。"""
    if mkt == "us":
        return time.strftime("%Y-%m-%d", time.localtime(time.time() - 86400))
    if mkt == "cr":
        return time.strftime("%Y-%m-%d", time.gmtime())
    return time.strftime("%Y-%m-%d")


def _fetch_sina_daily_kline(symbol, n=12):
    """腾讯限流时的日K回退(不复权, 成交量统一成手)。"""
    try:
        arr = _http_json(SINA_KLINE_URL.format(sym=symbol, n=n), SINA_HDR, timeout=8)
        if not isinstance(arr, list):
            return []
        out = []
        for x in arr:
            if not isinstance(x, dict):
                continue
            date = str(x.get("day") or "")[:10]
            o = to_float(x.get("open"))
            c = to_float(x.get("close"))
            h = to_float(x.get("high"))
            l = to_float(x.get("low"))
            v = to_float(x.get("volume"), 0)
            if date and None not in (o, c, h, l):
                out.append({"date": date, "open": o, "close": c, "high": h,
                            "low": l, "volume": (v or 0) / 100.0})
        return out
    except Exception:
        return []


def fetch_daily_kline(symbol, n=12):
    """日K(腾讯前复权, 失败回退新浪): 返回 list[dict(date,open,close,high,low,volume)]
    旧->新, 失败返回 []。A股/港股直接用 sh/sz/bj/hk 前缀代码;
    美股优先 Yahoo(与因子选股同源), 再回退腾讯/Nasdaq; 加密用 crBTCUSDT。"""
    if symbol.startswith("cr"):
        return fetch_crypto_bars(symbol[2:], n)
    if symbol.startswith("us"):
        bars = _fetch_yahoo_daily(symbol, n)
        if bars:
            return bars
    global _KLINE_TENCENT_OFF_UNTIL, _KLINE_TENCENT_FAILS
    if time.time() >= _KLINE_TENCENT_OFF_UNTIL:
        try:
            qsym = _us_tencent_code(symbol)
            node = (_http_json(KLINE_URL.format(sym=qsym, n=n), KLINE_HDR, timeout=3).get("data") or {}).get(qsym) or {}
            arr = node.get("qfqday") or node.get("day") or []
            out = []
            for b in arr:
                if isinstance(b, (list, tuple)) and len(b) >= 6:
                    out.append({"date": str(b[0]), "open": to_float(b[1]), "close": to_float(b[2]),
                                "high": to_float(b[3]), "low": to_float(b[4]), "volume": to_float(b[5], 0)})
            if out:
                with _KLINE_TEN_LOCK:
                    _KLINE_TENCENT_FAILS = 0
                return out
        except Exception:
            pass
        with _KLINE_TEN_LOCK:
            _KLINE_TENCENT_FAILS += 1
            if _KLINE_TENCENT_FAILS >= 3:
                _KLINE_TENCENT_OFF_UNTIL = time.time() + 600
    bars = _fetch_sina_daily_kline(symbol, n)
    if bars:
        return bars
    if symbol.startswith("us"):
        tick = _us_ticker(symbol)
        if tick:
            bars = fetch_nasdaq_daily(tick, n)
            if bars:
                return bars
        try:
            if hasattr(factor_engine, "_fetch_em_us_bars"):
                tick = _us_ticker(symbol) or symbol[2:]
                rows = factor_engine._fetch_em_us_bars(tick, n)
                if rows:
                    return [{"date": r[0], "open": r[1], "close": r[2], "high": r[3],
                             "low": r[4], "volume": r[5]} for r in rows]
        except Exception:
            pass
    elif symbol[:2] in ("sh", "sz", "bj", "hk"):
        try:
            secid = factor_engine.flow_secid(symbol)
            if secid and hasattr(factor_engine, "_fetch_em_kline_secid"):
                rows = factor_engine._fetch_em_kline_secid(secid, n)
                if rows:
                    return [{"date": r[0], "open": r[1], "close": r[2], "high": r[3],
                             "low": r[4], "volume": r[5]} for r in rows]
        except Exception:
            pass
    return []


def derive_prev_metrics(bars, today_ref, us=False):
    """从日K(旧->新)提取「昨日」截面指标(当日未定型 bar 不参与):
    p=昨日涨幅%  s=截至昨日连涨天数  vr=昨日量/前5日均量。数据不足返回 None。"""
    hist = [b for b in bars if b.get("close")]
    if us:
        # Yahoo 美股日线包含盘中未收盘 bar: 只保留 <= 参照日 的已完成交易日
        hist = [b for b in hist if b["date"][:10] <= today_ref]
    elif hist and hist[-1]["date"][:10] == today_ref:
        hist = hist[:-1]                      # 剔除当日(盘中未定型)bar
    if len(hist) < 2:
        return None
    prev, prev2 = hist[-1], hist[-2]
    m = {"p": round((prev["close"] / prev2["close"] - 1) * 100, 2)}
    streak = 0                                # 截至昨日的连涨天数
    for i in range(len(hist) - 1, 0, -1):
        if hist[i]["close"] > hist[i - 1]["close"]:
            streak += 1
        else:
            break
    m["s"] = streak
    vols = [b["volume"] for b in hist[-6:-1] if b.get("volume")]
    if len(vols) == 5 and prev.get("volume"):
        avg = sum(vols) / 5.0
        if avg > 0:
            m["vr"] = round(prev["volume"] / avg, 2)
    return m


def fetch_prev_metrics(symbol):
    """带缓存的昨日指标(当日有效, 内存+磁盘), 失败负缓存 10 分钟。
    symbol 形如 sh600519 / hk00700 / usAAPL.OQ。"""
    if symbol in _KLINE_CACHE:
        return _KLINE_CACHE[symbol]
    fail = _KLINE_FAIL_TS.get(symbol)
    if fail and time.time() - fail < _KLINE_FAIL_TTL:
        return None
    m = derive_prev_metrics(fetch_daily_kline(symbol), _kline_today_ref(symbol[:2]),
                            us=symbol.startswith("us"))
    if m is None:
        _KLINE_FAIL_TS[symbol] = time.time()
        return None
    _KLINE_CACHE[symbol] = m
    if cache_db is not None:
        cache_db.put("prev", symbol,
                     {"date": time.strftime("%Y-%m-%d"), "m": m})
    return m


def _warm_prev(ksym):
    """后台补齐昨日指标; 同一标的只跑一个线程, 不阻塞行情主循环。"""
    with _PREV_LOCK:
        if ksym in _PREV_INFLIGHT or ksym in _KLINE_CACHE:
            return
        fail = _KLINE_FAIL_TS.get(ksym)
        if fail and time.time() - fail < _KLINE_FAIL_TTL:
            return
        _PREV_INFLIGHT.add(ksym)

    def work():
        try:
            fetch_prev_metrics(ksym)
        finally:
            with _PREV_LOCK:
                _PREV_INFLIGHT.discard(ksym)

    threading.Thread(target=work, daemon=True).start()


def _load_kline_cache():
    today = time.strftime("%Y-%m-%d")
    if cache_db is not None:
        for sym, ent in cache_db.load_all("prev").items():
            data = ent.get("data")
            if (isinstance(data, dict) and data.get("date") == today
                    and isinstance(data.get("m"), dict)):
                _KLINE_CACHE[sym] = data["m"]
        if _KLINE_CACHE:
            return
    try:
        with open(_KLINE_CACHE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        if data.get("_saved") == today:
            for k, v in data.items():
                if not k.startswith("_") and isinstance(v, dict):
                    _KLINE_CACHE[k] = v
            if cache_db is not None and _KLINE_CACHE:
                cache_db.put_many("prev", {
                    k: {"date": today, "m": v} for k, v in _KLINE_CACHE.items()})
    except Exception:
        pass


def _save_kline_cache():
    """昨日指标已按 symbol 写入 SQLite; 这里只清理超过 3 天的行。"""
    if cache_db is not None:
        cache_db.prune("prev", 3 * 86400)
        return
    try:
        data = {"_saved": time.strftime("%Y-%m-%d")}
        data.update(_KLINE_CACHE)
        with open(_KLINE_CACHE_FILE, "w", encoding="utf-8") as f:
            json.dump(data, f, ensure_ascii=False)
    except Exception:
        pass


_INDUSTRY_CACHE = {}
_INDUSTRY_CACHE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "industry_cache.json")


def _load_industry_cache():
    try:
        with open(_INDUSTRY_CACHE_FILE, "r", encoding="utf-8") as f:
            _INDUSTRY_CACHE.update(json.load(f))
    except Exception:
        pass


def _save_industry_cache():
    try:
        with open(_INDUSTRY_CACHE_FILE, "w", encoding="utf-8") as f:
            json.dump(_INDUSTRY_CACHE, f, ensure_ascii=False)
    except Exception:
        pass


def fetch_industry(symbol):
    """行业(申万二级): 先查内存缓存, 未命中走东财 F10 接口并缓存。symbol 形如 sh600519。
    备用: 东财 push2 行情快照 f127(行业) -> 因子模块本地风格缓存。"""
    if symbol in _INDUSTRY_CACHE:
        return _INDUSTRY_CACHE[symbol]
    result = "—"
    try:
        url = ("https://emweb.securities.eastmoney.com/PC_HSF10/CompanySurvey/PageAjax"
               f"?code={symbol.upper()}")
        hdr = {"User-Agent": UA["User-Agent"], "Referer": "https://emweb.securities.eastmoney.com/"}
        data = _http_json(url, hdr, timeout=6)
        jbzl = data.get("jbzl") or []
        if jbzl:
            em = jbzl[0].get("EM2016") or ""
            parts = [p for p in em.split("-") if p]
            result = parts[1] if len(parts) >= 2 else (parts[0] if parts else "—")
    except Exception:
        pass
    if result == "—" and time.time() >= _EM_QUOTE_OFF_UNTIL:
        # 备用1: 东财 push2 行情快照的行业字段 f127(东财批量行情熔断中则跳过)
        try:
            cands = em_quote_candidates(symbol)
            if cands:
                data = _http_json(EM_QUOTE_GET_URL.format(secid=cands[0], fields="f57,f58,f127"),
                                  EM_HDR, timeout=6)
                ind = str((data.get("data") or {}).get("f127") or "").strip()
                if ind and ind not in ("-", "--"):
                    result = ind
        except Exception:
            pass
    if result == "—" and factor_engine is not None and hasattr(factor_engine, "_load_style_cache"):
        # 备用2: 因子模块落盘的风格缓存(行业/市值, 7 天内有效)
        try:
            sm = factor_engine._load_style_cache() or {}
            ent = sm.get(symbol) or sm.get(symbol.lower())
            ind = ent.get("industry") if isinstance(ent, dict) else None
            if ind:
                result = str(ind)
        except Exception:
            pass
    if result != "—":
        _INDUSTRY_CACHE[symbol] = result
    return result


# ---------------------------------------------------------------------------
# 板块概念(东财「所属板块」): 行业/概念/地域板块 + 当日板块涨幅
# ---------------------------------------------------------------------------

EM_SLIST_URL = ("https://push2.eastmoney.com/api/qt/slist/get?spt=3&fltt=2&invt=2"
                "&secid={secid}&pn=1&pz=100&fields=f12,f13,f14,f3")
_CONCEPT_CACHE = {}
_CONCEPT_FAIL = {}
_CONCEPT_TTL = 86400.0
_CONCEPT_CACHE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                   "concept_cache.json")


def _load_concept_cache():
    """加载本地概念缓存(过期的也保留, 接口不可用时作为兜底数据返回)。"""
    try:
        with open(_CONCEPT_CACHE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        for k, v in data.items():
            if k.startswith("_"):
                continue
            if isinstance(v, dict) and v.get("items"):
                _CONCEPT_CACHE[k] = v
    except Exception:
        pass


def _save_concept_cache():
    try:
        with open(_CONCEPT_CACHE_FILE, "w", encoding="utf-8") as f:
            json.dump(_CONCEPT_CACHE, f, ensure_ascii=False)
    except Exception:
        pass


def fetch_concepts(symbol):
    """A股/ETF 所属板块概念: [{code,name,pct}]。非 A 股返回 []。"""
    c = classify_symbol(symbol)
    if not c or c[2] not in ("sh", "sz", "bj"):
        return []
    tcode, disp, mkt = c
    now = time.time()
    hit = _CONCEPT_CACHE.get(tcode)
    if hit and now - float(hit.get("ts") or 0) < _CONCEPT_TTL:
        return hit.get("items") or []
    stale = (hit.get("items") or []) if hit else []
    fail = _CONCEPT_FAIL.get(tcode)
    if fail and now - fail < 600:
        return stale
    try:
        secid = ("1." if mkt == "sh" else "0.") + disp
        data = _http_json(EM_SLIST_URL.format(secid=secid), EM_HDR, timeout=6)
        data = data.get("data") or {}
        diff = data.get("diff") or {}
        rows = list(diff.values()) if isinstance(diff, dict) else diff
        items = []
        seen = set()
        for r in rows:
            name = str(r.get("f14") or "").strip()
            code = str(r.get("f12") or "")
            if not name or not code.startswith("BK") or name in seen:
                continue
            seen.add(name)
            items.append({"code": code, "name": name,
                          "pct": to_float(r.get("f3"))})
        if not items:
            raise ValueError("empty")
        _CONCEPT_CACHE[tcode] = {"ts": now, "items": items}
        return items
    except Exception:
        _CONCEPT_FAIL[tcode] = now
        return stale


def concepts_text(items, n=3):
    """概念列表 -> 表格单行摘要(取前 n 个)。"""
    names = [x.get("name") for x in (items or []) if x.get("name")]
    if not names:
        return "—"
    return "·".join(names[:n]) + ("…" if len(names) > n else "")


# ---------------------------------------------------------------------------
# 开盘倾向: 横截面多因子打分 (量化选股)
# ---------------------------------------------------------------------------
# 把原「启发式单指标」升级为「多因子横截面打分」:
#   1) 每个因子在候选集内做分位排名(0~1), 天然稳健、抗离群值、量纲统一
#   2) 因子按先验权重线性合成, 权重和为 1, 映射到 0~100
#   3) 标签用固定阈值(60/40), 约对应前/后 15~20%「高开」/「低开」
# 因子分三类:
#   - 时间序列因子(当日 vs 昨日, 来自日K): 动量加速度(涨幅差)、连涨天数、昨日量能
#   - 当日截面因子(实时快照): 尾盘强度、量比、换手、成交额、日内动量
#   - 消息面因子(近24h资讯): 利好/利空条数差
# 说明: 权重为「先验假设」。本工具离线、无历史数据, 未做 IC/回测估计;
#       仅作强弱排序参考, 不构成任何预测保证。
# ---------------------------------------------------------------------------

# 因子权重(和为 1): 涨幅加速 > 消息面/尾盘强度 > 量比/连涨/昨日量能/换手 > 成交额/当日动量
FACTOR_WEIGHTS = {
    "accel":          0.20,   # 动量加速度(核心): 今日涨幅 - 昨日涨幅, >0 为动能增强
    "news":           0.15,   # 24h消息面: 利好条数 - 利空条数(关键词启发式)
    "close_position": 0.15,   # 收盘位置(尾盘强度): (收盘-最低)/(最高-最低)
    "volume_ratio":   0.10,   # 量比(动能): 当日量能相对 5 日均量的放大
    "up_streak":      0.10,   # 连涨天数(含今日): 趋势持续性
    "vol_prev_ratio": 0.10,   # 昨日量/前5日均量: 前日资金介入度
    "turnover":       0.10,   # 换手率(关注度/流动性)
    "amount":         0.05,   # 成交额(资金规模, 取对数)
    "momentum":       0.05,   # 当日涨跌幅(筛选区间窄, 区分度低)
}

# 开盘倾向标签阈值(0~100 分)。
# 9 因子合成分位加权的分布集中在中位附近(约50±10), 60/40 约对应前/后 15~20%。
BIAS_HIGH = 60
BIAS_LOW = 40

# 买入候选信号阈值(0~4 项共振)
SIGNAL_STRONG = 4          # 4 项全共振: 强候选(深黄底)
SIGNAL_CAND = 3            # >=3 项: 候选(浅黄底)


def buy_signal(row):
    """买入候选信号: 统计 4 项多头条件的共振数(0~4)。
    条件: 开盘倾向>=60 / 涨幅差>0(今日强于昨日) / 连涨>=2天(含今日) / 24h无利空消息。
    缺失数据按不满足处理(保守)。仅作筛选参考, 不构成投资建议。"""
    checks = (
        row.get("bias") is not None and row["bias"] >= BIAS_HIGH,
        row.get("delta") is not None and row["delta"] > 0,
        row.get("streak") is not None and row["streak"] >= 2,
        row.get("news_score") is not None and row["news_score"] >= 0,
    )
    return sum(1 for ok in checks if ok)


def _f_close_position(row):
    """收盘位置: (收盘-最低)/(最高-最低), 越接近 1 越强(尾盘强势)。"""
    high, low, price = row.get("high"), row.get("low"), row.get("price")
    if high is None or low is None or price is None or high <= low:
        return None
    return (price - low) / (high - low)


def _f_momentum(row):
    return row.get("pct")


def _f_accel(row):
    """动量加速度: 今日涨幅 - 昨日涨幅(百分点)。>0 = 涨幅扩大或跌幅收窄(动能增强)。"""
    return row.get("delta")


def _f_up_streak(row):
    """连涨天数(含今日): 趋势持续性。今日下跌则为 0。"""
    return row.get("streak")


def _f_vol_prev_ratio(row):
    """昨日量/前5日均量: 今日启动前一日是否已有资金放量介入。"""
    return row.get("vr")


def _f_news(row):
    """24h消息面得分: 利好条数 - 利空条数(关键词启发式)。>0 = 近24h偏利好。"""
    return row.get("news_score")


def _f_volume_ratio(row):
    return row.get("lb")


def _f_turnover(row):
    return row.get("hs")


def _f_amount(row):
    """成交额取对数: 金额重尾分布, 对数压缩后更接近正态, 利于横截面比较。"""
    a = row.get("amount")
    if a is None or a <= 0:
        return None
    return math.log10(a)


_FACTOR_EXTRACTORS = {
    "accel": _f_accel,
    "up_streak": _f_up_streak,
    "vol_prev_ratio": _f_vol_prev_ratio,
    "news": _f_news,
    "close_position": _f_close_position,
    "volume_ratio": _f_volume_ratio,
    "turnover": _f_turnover,
    "momentum": _f_momentum,
    "amount": _f_amount,
}


def _percentile_rank(values):
    """横截面分位排名(平均秩法), 返回 [0,1]; 缺失值(None)返回 None。
    稳健: 不依赖原始量纲, 抗极端值。"""
    n = len(values)
    ranked = [None] * n
    pairs = sorted(((i, v) for i, v in enumerate(values) if v is not None),
                   key=lambda t: t[1])
    m = len(pairs)
    if m == 0:
        return ranked
    j = 0
    while j < m:
        k = j
        while k < m and pairs[k][1] == pairs[j][1]:
            k += 1
        avg = (j + k - 1) / (2.0 * (m - 1)) if m > 1 else 0.5
        for idx, _ in pairs[j:k]:
            ranked[idx] = avg
        j = k
    return ranked


def open_bias_composite(rows, weights=FACTOR_WEIGHTS):
    """对候选集做横截面多因子合成, 就地写入每行的 bias(0~100) 与 bias_label。

    流程: 提取原始因子 -> 分位排名 -> 加权求和 -> 缩放 0~100 -> 阈值标签。
    缺失因子按中性(0.5)处理, 不奖励也不惩罚, 属保守做法。
    """
    if not rows:
        return rows
    raw = {name: [_FACTOR_EXTRACTORS[name](r) for r in rows] for name in weights}
    ranks = {name: _percentile_rank(raw[name]) for name in weights}
    for i, r in enumerate(rows):
        score = 0.0
        for name, w in weights.items():
            rk = ranks[name][i]
            if rk is None:
                rk = 0.5
            score += w * rk
        score = round(score * 100)
        r["bias"] = score
        r["bias_label"] = "高开" if score >= BIAS_HIGH else ("低开" if score <= BIAS_LOW else "中性")
    return rows


def detail_url(mkt, disp):
    """详情页: 美股雪球, A股/港股腾讯, 加密货币 Binance。"""
    if mkt == "us":
        return f"https://xueqiu.com/S/{disp}"
    if mkt == "hk":
        return f"https://gu.qq.com/hk{disp}"
    if mkt == "cr":
        return f"https://www.binance.com/en/trade/{disp}USDT"
    return f"https://gu.qq.com/{mkt}{disp}"   # sh / sz / bj


# ---------------------------------------------------------------------------
# 综合评估: 基本面 + 消息面 + 技术面 + 买入区间
# ---------------------------------------------------------------------------

def is_etf(raw):
    c = classify_symbol(raw)
    if not c or c[2] not in ("sh", "sz"):
        return False
    code = c[1]
    return code.startswith(("15", "16", "18", "50", "51", "52", "56", "58"))


# 自选盯盘的分市场页面: (key, 标签)
WATCH_PAGES = (("all", "全部"), ("a", "A股"), ("etf", "ETF"), ("hk", "港股"),
               ("us", "美股"), ("cr", "加密"))


def watch_market_key(raw):
    """自选股所属市场页: a=A股(沪/深/北), etf=ETF/LOF, hk/us/cr; 无法识别的按 A股 处理。"""
    c = classify_symbol(raw)
    if not c:
        return "a"
    mkt = c[2]
    if mkt in ("sh", "sz", "bj"):
        return "etf" if is_etf(raw) else "a"
    if mkt in ("hk", "us", "cr"):
        return mkt
    return "a"


def _fetch_em_fundamentals_snapshot(tcode):
    """东财 push2 行情快照(fltt=2) -> 估值字段; 腾讯行情不可用时兜底。"""
    if time.time() < _EM_QUOTE_OFF_UNTIL:
        return {}
    try:
        cands = em_quote_candidates(tcode)
        if not cands:
            return {}
        data = _http_json(EM_QUOTE_GET_URL.format(
            secid=cands[0], fields="f43,f116,f117,f162,f167,f168,f174,f175"),
            EM_HDR, timeout=6)
        d = (data or {}).get("data") or {}
        pe = _raw_float(d.get("f162"))
        pb = _raw_float(d.get("f167"))
        cap = _raw_float(d.get("f117")) or _raw_float(d.get("f116"))
        hs = _raw_float(d.get("f168"))
        return {"pe": pe if pe and pe > 0 else None,
                "pb": pb if pb and pb > 0 else None,
                "mktcap": (cap / 1e8) if cap else None,
                "turnover": hs if hs and hs >= 0 else None,
                "high52": _raw_float(d.get("f174")),
                "low52": _raw_float(d.get("f175")),
                "_fb": "eastmoney"}
    except Exception:
        return {}


def fetch_tencent_fundamentals(tcode):
    """腾讯长格式里的估值字段; 腾讯不可用时回退东财行情快照; 均失败返回空。"""
    if not tcode or tcode.startswith("cr"):
        return {}
    try:
        raw = _http("https://qt.gtimg.cn/q=" + tcode, UA, timeout=6).decode("gbk", "replace")
        p = raw.split('"')[1].split("~")
        if len(p) < 50:
            return _fetch_em_fundamentals_snapshot(tcode)
        us = tcode.startswith("us")
        pe = _raw_float(p[39])
        pb = None if us else _raw_float(p[46] if not tcode.startswith("hk") else p[58])
        mktcap = _raw_float(p[45]) or _raw_float(p[44])
        turnover = _raw_float(p[38])
        h52 = _raw_float(p[48] if us else p[47])
        l52 = _raw_float(p[49] if us else p[48])
        return {"pe": pe if pe and pe > 0 else None,
                "pb": pb if pb and pb > 0 else None,
                "mktcap": mktcap, "turnover": turnover,
                "high52": h52, "low52": l52}
    except Exception:
        return _fetch_em_fundamentals_snapshot(tcode)


def _eval_sma(vals, n):
    return sum(vals[-n:]) / n if len(vals) >= n else None


def _eval_ema(vals, n):
    if not vals:
        return []
    k = 2.0 / (n + 1.0)
    out = [vals[0]]
    for x in vals[1:]:
        out.append(out[-1] + (x - out[-1]) * k)
    return out


def _eval_rsi(closes, n=14):
    if len(closes) <= n:
        return None
    gains, losses = [], []
    for i in range(1, len(closes)):
        d = closes[i] - closes[i - 1]
        gains.append(max(d, 0.0))
        losses.append(max(-d, 0.0))
    ag = sum(gains[-n:]) / n
    al = sum(losses[-n:]) / n
    if al <= 0:
        return 100.0
    return 100.0 - 100.0 / (1.0 + ag / al)


def _eval_atr(highs, lows, closes, n=14):
    if len(closes) <= n:
        return None
    trs = []
    for i in range(1, len(closes)):
        trs.append(max(highs[i] - lows[i],
                       abs(highs[i] - closes[i - 1]),
                       abs(lows[i] - closes[i - 1])))
    return sum(trs[-n:]) / n


def _eval_kdj(highs, lows, closes, n=9):
    if len(closes) < n:
        return None, None, None
    k = d = 50.0
    for i in range(n - 1, len(closes)):
        hh, ll = max(highs[i - n + 1:i + 1]), min(lows[i - n + 1:i + 1])
        rsv = 50.0 if hh <= ll else (closes[i] - ll) / (hh - ll) * 100.0
        k = (2.0 * k + rsv) / 3.0
        d = (2.0 * d + k) / 3.0
    return k, d, 3.0 * k - 2.0 * d


def _eval_adx(highs, lows, closes, n=14):
    if len(closes) < n + 2:
        return None, None, None
    tr, pdm, ndm = [], [], []
    for i in range(1, len(closes)):
        tr.append(max(highs[i] - lows[i], abs(highs[i] - closes[i - 1]),
                      abs(lows[i] - closes[i - 1])))
        up, dn = highs[i] - highs[i - 1], lows[i - 1] - lows[i]
        pdm.append(up if up > dn and up > 0 else 0.0)
        ndm.append(dn if dn > up and dn > 0 else 0.0)
    atr, sp, sn = sum(tr[:n]), sum(pdm[:n]), sum(ndm[:n])
    dxs = []
    for i in range(n, len(tr)):
        atr = atr - atr / n + tr[i]
        sp = sp - sp / n + pdm[i]
        sn = sn - sn / n + ndm[i]
        pdi = 100.0 * sp / atr if atr > 0 else 0.0
        ndi = 100.0 * sn / atr if atr > 0 else 0.0
        s = pdi + ndi
        dxs.append(0.0 if s <= 0 else 100.0 * abs(pdi - ndi) / s)
    if atr <= 0:
        return None, None, None
    adx = sum(dxs[-n:]) / len(dxs[-n:]) if dxs else None
    return 100.0 * sp / atr, 100.0 * sn / atr, adx


def _eval_cci(highs, lows, closes, n=20):
    if len(closes) < n:
        return None
    tp = [(highs[i] + lows[i] + closes[i]) / 3.0 for i in range(len(closes))]
    ma = sum(tp[-n:]) / n
    md = sum(abs(tp[j] - ma) for j in range(len(tp) - n, len(tp))) / n
    return None if md <= 0 else (tp[-1] - ma) / (0.015 * md)


def _eval_wr(highs, lows, closes, n=14):
    if len(closes) < n:
        return None
    hh, ll = max(highs[-n:]), min(lows[-n:])
    return None if hh <= ll else (hh - closes[-1]) / (hh - ll) * 100.0


def _eval_trix(closes, n=12):
    if len(closes) < n * 2:
        return None
    e1 = _eval_ema(closes, n)
    e2 = _eval_ema(e1, n)
    e3 = _eval_ema(e2, n)
    if len(e3) < 2 or not e3[-2]:
        return None
    return e3[-1] / e3[-2] - 1.0


def technical_snapshot(bars, price=None):
    bars = [b for b in bars if b.get("close") is not None]
    if len(bars) < 25:
        return {"bars": len(bars)}
    closes = [b["close"] for b in bars]
    highs = [b.get("high") or b["close"] for b in bars]
    lows = [b.get("low") or b["close"] for b in bars]
    vols = [b.get("volume") or 0 for b in bars]
    price = price or closes[-1]
    ma5, ma10 = _eval_sma(closes, 5), _eval_sma(closes, 10)
    ma20, ma60 = _eval_sma(closes, 20), _eval_sma(closes, 60)
    e12, e26 = _eval_ema(closes, 12), _eval_ema(closes, 26)
    dif = [a - b for a, b in zip(e12, e26)]
    dea = _eval_ema(dif, 9)
    macd_hist = (dif[-1] - dea[-1]) if dif and dea else None
    rsi = _eval_rsi(closes, 14)
    atr = _eval_atr(highs, lows, closes, 14)
    std20 = None
    if len(closes) >= 20:
        m = sum(closes[-20:]) / 20.0
        std20 = math.sqrt(sum((x - m) ** 2 for x in closes[-20:]) / 20.0)
    boll_up = (ma20 + 2 * std20) if (ma20 is not None and std20 is not None) else None
    boll_low = (ma20 - 2 * std20) if (ma20 is not None and std20 is not None) else None
    ret5 = closes[-1] / closes[-6] - 1 if len(closes) >= 6 else None
    ret20 = closes[-1] / closes[-21] - 1 if len(closes) >= 21 else None
    high20, low20 = max(highs[-20:]), min(lows[-20:])
    high60 = max(highs[-60:]) if len(highs) >= 60 else high20
    low60 = min(lows[-60:]) if len(lows) >= 60 else low20
    vol20 = None
    if len(closes) >= 21:
        lr = [math.log(closes[i] / closes[i - 1]) for i in range(len(closes) - 20, len(closes))]
        m = sum(lr) / len(lr)
        vol20 = math.sqrt(sum((x - m) ** 2 for x in lr) / (len(lr) - 1)) * math.sqrt(252)
    close_pos20 = ((closes[-1] - low20) / (high20 - low20)) if high20 > low20 else 0.5
    trend = "震荡"
    if ma20 is not None and ma60 is not None:
        if price > ma20 > ma60:
            trend = "多头"
        elif price < ma20 < ma60:
            trend = "空头"
    atr = atr or price * 0.02
    if price > high20 * 1.01:
        style = "突破回踩"
        buy_low = max(high20 - 0.3 * atr, price - 1.0 * atr)
        buy_high = min(price, max(high20 + 0.2 * atr, buy_low + 0.4 * atr))
    elif trend == "多头":
        style = "趋势回调"
        buy_low = max(low20, price - 1.5 * atr, (ma20 or low20) - 0.3 * atr)
        buy_high = min(price, max((ma20 or price) + 0.5 * atr, buy_low + 0.6 * atr))
    elif trend == "空头":
        style = "等待企稳"
        buy_low = max(low20, price - 1.5 * atr)
        buy_high = min(price, max(buy_low + 0.5 * atr, (ma20 or price) - 1.0 * atr))
    else:
        style = "区间低吸"
        buy_low = max(low20, price - 1.2 * atr, (ma20 or price) - 0.8 * atr)
        buy_high = min(price, max(buy_low + 0.6 * atr, (ma20 or price) - 0.2 * atr))
    if buy_high <= buy_low:
        buy_high = min(price, buy_low * 1.01)
    if buy_high <= buy_low:
        buy_low, buy_high = price * 0.98, price
    stop = buy_low - 0.8 * atr
    resistance = high20 if high20 > price else high60
    target = max(resistance, buy_high + 2 * atr)
    # 指标交叉信号(当日)
    kdj_k, kdj_d, kdj_j = _eval_kdj(highs, lows, closes)
    pdi, ndi, adx = _eval_adx(highs, lows, closes)
    cci = _eval_cci(highs, lows, closes)
    wr = _eval_wr(highs, lows, closes)
    trix = _eval_trix(closes)
    dif_prev = dea_prev = None
    if len(dif) >= 2 and len(dea) >= 2:
        dif_prev, dea_prev = dif[-2], dea[-2]
    macd_cross = 0
    if dif_prev is not None and dea_prev is not None:
        prev = dif_prev - dea_prev
        cur = dif[-1] - dea[-1]
        macd_cross = 1 if prev <= 0 < cur else (-1 if prev >= 0 > cur else 0)
    kdj_cross = 0
    if kdj_k is not None and kdj_d is not None:
        k_prev, d_prev, _j = _eval_kdj(highs[:-1], lows[:-1], closes[:-1])
        if k_prev is not None:
            prev = k_prev - d_prev
            cur = kdj_k - kdj_d
            kdj_cross = 1 if prev <= 0 < cur else (-1 if prev >= 0 > cur else 0)
    vol5 = sum(vols[-5:]) / 5.0 if len(vols) >= 5 else None
    vol20ma = sum(vols[-20:]) / 20.0 if len(vols) >= 20 else None
    vol_ratio = (vol5 / vol20ma) if (vol5 and vol20ma) else None
    return {
        "bars": len(bars), "price": price,
        "ma5": ma5, "ma10": ma10, "ma20": ma20, "ma60": ma60,
        "rsi": rsi, "atr": atr, "macd_hist": macd_hist,
        "boll_up": boll_up, "boll_low": boll_low,
        "ret5": ret5, "ret20": ret20, "vol20": vol20,
        "high20": high20, "low20": low20, "high60": high60, "low60": low60,
        "close_pos20": close_pos20, "trend": trend, "style": style,
        "buy_low": buy_low, "buy_high": buy_high, "stop": stop, "target": target,
        "dif": dif[-1] if dif else None, "dea": dea[-1] if dea else None,
        "macd_cross": macd_cross,
        "kdj_k": kdj_k, "kdj_d": kdj_d, "kdj_j": kdj_j, "kdj_cross": kdj_cross,
        "adx": adx, "pdi": pdi, "ndi": ndi, "cci": cci, "wr": wr, "trix": trix,
        "vol_ratio": vol_ratio,
    }


def _eval_price(v, mkt, etf):
    if v is None:
        return "--"
    if mkt == "cr":
        return fmt_crypto_price(v)
    if etf:
        return f"{v:.3f}"
    return fmt_price(v)


def collect_evaluation(code, quote=None, factor_row=None):
    c = classify_symbol(code)
    if not c:
        return {"error": "无法识别该代码"}
    tcode, disp, mkt = c
    etf = is_etf(code)
    if quote is None:
        if mkt == "cr":
            q, _ = fetch_crypto_quotes([code])
        else:
            q, _ = fetch_quotes_auto([(code, sina_code(code), tcode)])
        quote = q.get(code)
    bars = fetch_daily_kline(tcode, 120)
    asof = bars[-1].get("date") if bars else ""
    tech = technical_snapshot(bars, price=(quote or {}).get("price"))
    fund = fetch_tencent_fundamentals(tcode)
    ynews = []
    if mkt == "cr":
        fund = {"kind": "crypto"}
    else:
        fund["kind"] = "etf" if etf else "stock"
        if mkt == "us":
            tick = _us_ticker(tcode) or disp
            with ThreadPoolExecutor(max_workers=3) as ex:
                f_nas = ex.submit(fetch_nasdaq_summary, tick)
                f_sec = ex.submit(fetch_sec_fundamentals, tick)
                f_news = ex.submit(fetch_yahoo_news, tick, 6)
                nas = f_nas.result()
                sec = f_sec.result()
                ynews = f_news.result()
            if nas:
                if nas.get("mktcap"):
                    fund["mktcap"] = nas["mktcap"] / 1e8
                for k in ("sector", "industry", "high52", "low52",
                          "avg_volume", "one_year_target", "dividend", "yield"):
                    if nas.get(k) is not None:
                        fund[k] = nas[k]
            if sec:
                fund.update({k: v for k, v in sec.items() if v is not None})
            pr = (quote or {}).get("price")
            if pr and sec.get("eps") and fund.get("pe") is None:
                fund["pe"] = pr / sec["eps"]
            if pr and sec.get("equity") and sec.get("shares"):
                bvps = sec["equity"] / sec["shares"]
                if bvps > 0 and fund.get("pb") is None:
                    fund["pb"] = pr / bvps
            # 国内直连回退: 东财美股详情补 PB/市值/换手/52周/行业
            emf = fetch_em_us_fundamentals(tick)
            for k in ("pb", "mktcap", "turnover", "high52", "low52",
                      "prev_close", "industry"):
                if emf.get(k) is not None and fund.get(k) is None:
                    fund[k] = emf[k]
            if emf.get("name") and not (quote or {}).get("name"):
                fund["name"] = emf["name"]
    industry = ""
    if mkt in ("sh", "sz", "bj") and not etf:
        try:
            industry = fetch_industry(tcode)
        except Exception:
            industry = ""
    if not industry:
        industry = fund.get("industry") or fund.get("sector") or ""
    concepts = fetch_concepts(tcode) if mkt in ("sh", "sz", "bj") else []
    news, nstats = [], {"n_pos": 0, "n_neg": 0}
    if mkt in ("sh", "sz", "bj", "hk", "us"):
        try:
            em_news, _em_stats = fetch_stock_news(mkt, disp, (quote or {}).get("qt_code", ""))
        except Exception:
            em_news = []
        combined = []
        seen = set()
        for it in (ynews + em_news):
            title = str(it.get("title") or "")
            if title and title not in seen:
                seen.add(title)
                combined.append(it)
        combined.sort(key=lambda x: x.get("time") or "", reverse=True)
        news = combined[:12]
        nstats = {"n_pos": sum(1 for x in news if x.get("impact") == "利好"),
                  "n_neg": sum(1 for x in news if x.get("impact") == "利空")}
    price = (quote or {}).get("price") or tech.get("price")
    score = 50.0
    if tech.get("ma20") is not None:
        if price and price > tech["ma20"]:
            score += 8
        if tech.get("ma60") is not None and tech["ma20"] > tech["ma60"]:
            score += 8
        if tech.get("ma5") and tech["ma20"] and tech["ma5"] > tech["ma20"]:
            score += 4
        if tech.get("macd_hist") is not None and tech["macd_hist"] > 0:
            score += 6
        cross = tech.get("macd_cross") or 0
        if cross > 0:
            score += 3
        elif cross < 0:
            score -= 3
        kcross = tech.get("kdj_cross") or 0
        if kcross > 0:
            score += 2
        elif kcross < 0:
            score -= 2
        adx = tech.get("adx")
        if adx is not None and adx >= 25:
            score += 3 if (tech.get("pdi") or 0) > (tech.get("ndi") or 0) else -3
        if tech.get("ret20") is not None and tech["ret20"] > 0:
            score += 4
        if tech.get("ret5") is not None and tech["ret5"] > 0:
            score += 3
        rsi = tech.get("rsi")
        if rsi is not None:
            if 45 <= rsi <= 70:
                score += 4
            elif rsi > 75:
                score -= 6
            elif rsi < 30:
                score += 2
        vol = tech.get("vol20")
        if vol is not None:
            if vol < 0.4:
                score += 4
            elif vol > 0.8:
                score -= 5
        if tech.get("close_pos20", 0.5) > 0.5:
            score += 3
    pe, pb = fund.get("pe"), fund.get("pb")
    if pe is not None:
        if pe < 30:
            score += 2
        elif pe > 80:
            score -= 3
    if pb is not None:
        if pb < 5:
            score += 1
        elif pb > 10:
            score -= 3
    diff = nstats.get("n_pos", 0) - nstats.get("n_neg", 0)
    score += max(-4, min(4, diff))
    if factor_row:
        adv = factor_row.get("advice")
        if adv == "强候选":
            score += 3
        elif adv == "候选":
            score += 2
        elif adv == "观察":
            score -= 2
        elif adv == "回避":
            score -= 6
    score = max(0.0, min(95.0, score))
    if score >= 75:
        label = "偏多"
    elif score >= 60:
        label = "中性偏多"
    elif score >= 45:
        label = "中性"
    elif score >= 35:
        label = "偏弱"
    else:
        label = "回避"
    action = "可在区间内分批；跌破止损放弃"
    if tech.get("trend") == "空头" or score < 35:
        action = "暂不买入，等待企稳或放量突破"
    if factor_row and factor_row.get("advice") == "回避":
        action = "因子标注回避，暂不买入"
    zone_notes = []
    if tech.get("buy_low") is not None:
        if diff < 0:
            zone_notes.append("消息面偏空")
        if pe is not None and pe > 80:
            zone_notes.append("PE偏高")
        if pb is not None and pb > 10:
            zone_notes.append("PB偏高")
        if score < 45:
            zone_notes.append("综合评分偏弱")
        if zone_notes:
            shift = 0.3 * (tech.get("atr") or 0)
            low = max(tech.get("low20") or 0, tech["buy_low"] - shift)
            high = max(low * 1.005, tech["buy_high"] - shift)
            high = min(high, price) if price else high
            tech["buy_low"], tech["buy_high"] = low, high
            tech["stop"] = low - 0.8 * (tech.get("atr") or 0)
        elif diff > 0 and score >= 60:
            tech["buy_high"] = min(price, tech["buy_high"] + 0.1 * (tech.get("atr") or 0))
            zone_notes.append("消息面偏正，区间略上移")
        tech["zone_note"] = "；".join(zone_notes)
    return {
        "error": None, "code": code, "tcode": tcode, "disp": disp, "mkt": mkt,
        "etf": etf, "name": (quote or {}).get("name") or disp,
        "quote": quote or {}, "tech": tech, "fund": fund, "asof": asof,
        "news": news, "nstats": nstats, "factor": factor_row,
        "industry": industry,
        "concepts": concepts,
        "score": round(score), "label": label, "action": action,
    }


def format_evaluation(ev):
    if ev.get("error"):
        return [("warn", ev["error"])]
    q, t, f = ev["quote"], ev["tech"], ev["fund"]
    mkt, etf = ev["mkt"], ev["etf"]
    pf = lambda v: _eval_price(v, mkt, etf)
    market_label = "加密货币" if mkt == "cr" else ("ETF/LOF" if etf else MARKET_LABEL.get(mkt, mkt))
    lines = []
    add = lambda tag, text: lines.append((tag, text))
    qpct = q.get("pct")
    add("h", f"{ev['name']}  {ev['disp']}  ·  {market_label}")
    add("muted", f"现价 {pf(q.get('price'))}  涨跌 "
                 f"{('--' if qpct is None else f'{qpct:+.2f}%')}  ·  "
                 f"数据日 {ev.get('asof') or '--'}")
    add("h", "综合结论")
    add("buy" if ev["score"] >= 60 else "sell" if ev["score"] < 35 else "warn",
        f"综合评分 {ev['score']}/100 · {ev['label']}")
    if ev.get("factor"):
        fr = ev["factor"]
        add("muted", f"因子标注：{fr.get('advice') or '—'}  "
                     f"（得分 {fr.get('score'):.1f}，{fr.get('advice_reason') or ''}）")
    if t.get("buy_low") is not None:
        low, high = t["buy_low"], t["buy_high"]
        p = q.get("price")
        pull = ((low / p - 1) * 100) if p else None
        add("buy", f"建议买入区间：{pf(low)} ~ {pf(high)}"
                    + (f"（现价下方 {pull:+.1f}%）" if pull is not None else ""))
        add("muted", f"止损参考 {pf(t['stop'])}  ·  目标参考 {pf(t['target'])}  ·  形态：{t['style']}")
        if t.get("zone_note"):
            add("warn", f"区间调整依据：{t['zone_note']}")
    add("buy" if ev["score"] >= 60 else "warn", f"操作建议：{ev['action']}")

    add("h", "基本面")
    if f.get("kind") == "crypto":
        add("muted", f"24h成交额 {fmt_amount(q.get('amount'))} · 24h量 {fmt_vol(q.get('volume'))}")
        add("muted", "加密资产无公司 PE/PB/ROE，基本面维度按中性处理")
    elif etf:
        add("muted", f"规模/市值 {fmt_amount((f.get('mktcap') or 0) * 1e8)} · "
                     f"换手 {fmt_pct_plain(f.get('turnover'))} · "
                     f"52周 {pf(f.get('low52'))} ~ {pf(f.get('high52'))}")
        add("muted", "ETF 无个股 PE/PB；重点看流动性、跟踪指数与折溢价")
    else:
        add("muted", f"PE {f.get('pe') if f.get('pe') is not None else '--'}  ·  "
                     f"PB {f.get('pb') if f.get('pb') is not None else '--'}  ·  "
                     f"总市值 {fmt_amount((f.get('mktcap') or 0) * 1e8)}  ·  "
                     f"换手 {fmt_pct_plain(f.get('turnover'))}")
        ind = ev.get("industry") or "/".join(
            x for x in (f.get("sector"), f.get("industry")) if x) or "—"
        add("muted", f"52周 {pf(f.get('low52'))} ~ {pf(f.get('high52'))}  ·  行业 {ind}")
        sec_bits = []
        if f.get("revenue_growth") is not None:
            sec_bits.append(f"营收增长 {f['revenue_growth'] * 100:+.1f}%")
        if f.get("net_margin") is not None:
            sec_bits.append(f"净利率 {f['net_margin'] * 100:.1f}%")
        if f.get("roe") is not None:
            sec_bits.append(f"ROE {f['roe'] * 100:.1f}%")
        if f.get("eps") is not None:
            sec_bits.append(f"EPS {f['eps']:.2f}")
        if sec_bits:
            add("muted", "SEC财务：" + "  ·  ".join(sec_bits))
        if f.get("yield") is not None or f.get("one_year_target") is not None:
            bits = []
            if f.get("yield") is not None:
                bits.append(f"股息率 {f['yield']:.2f}%")
            if f.get("one_year_target") is not None:
                bits.append(f"1年目标 {pf(f['one_year_target'])}")
            if f.get("avg_volume") is not None:
                bits.append(f"平均量 {fmt_vol(f['avg_volume'])}")
            add("muted", "  ·  ".join(bits))

    conc = ev.get("concepts") or []
    if conc:
        shown = " · ".join(x.get("name") or "" for x in conc[:12])
        more = f" …共 {len(conc)} 个" if len(conc) > 12 else ""
        add("muted", f"板块概念：{shown}{more}")
    add("h", "消息面（近24h）")
    ns = ev.get("nstats") or {}
    if ev["mkt"] == "cr":
        add("muted", "加密货币暂无公司公告/资讯评分，消息面按中性处理")
    else:
        add("muted", f"利好 {ns.get('n_pos', 0)} 条 · 利空 {ns.get('n_neg', 0)} 条 · "
                     f"中性 {max(0, len(ev.get('news') or []) - ns.get('n_pos', 0) - ns.get('n_neg', 0))} 条")
        for it in (ev.get("news") or [])[:3]:
            tag = "buy" if it.get("impact") == "利好" else (
                "sell" if it.get("impact") == "利空" else "muted")
            pub = it.get("publisher")
            add(tag, f"· {it.get('time')}  {it.get('title')}"
                     + (f"（{pub}）" if pub else ""))

    add("h", "技术面")
    if not t.get("ma20"):
        add("warn", "日K数据不足，无法计算均线/ATR")
    else:
        add("muted", f"MA5 {pf(t.get('ma5'))}  MA10 {pf(t.get('ma10'))}  "
                     f"MA20 {pf(t.get('ma20'))}  MA60 {pf(t.get('ma60'))}")
        add("muted", f"RSI14 {('%.1f' % t['rsi']) if t.get('rsi') is not None else '--'}  ·  "
                     f"MACD柱 {('%.3f' % t['macd_hist']) if t.get('macd_hist') is not None else '--'}  ·  "
                     f"ATR% {('%.2f%%' % (t['atr'] / t['price'] * 100)) if t.get('atr') and t.get('price') else '--'}")
        add("muted", f"20日波动 {('%.1f%%' % (t['vol20'] * 100)) if t.get('vol20') is not None else '--'}  ·  "
                     f"20日支撑 {pf(t.get('low20'))} / 压力 {pf(t.get('high20'))}  ·  "
                     f"60日区间 {pf(t.get('low60'))} ~ {pf(t.get('high60'))}")
        add("muted", f"趋势 {t.get('trend')}  ·  收盘位置 {t.get('close_pos20', 0) * 100:.0f}%  "
                     f"·  布林 {pf(t.get('boll_low'))} ~ {pf(t.get('boll_up'))}")
        bits = []
        if t.get("dif") is not None and t.get("dea") is not None:
            state = "多头" if t["dif"] > t["dea"] else "空头"
            cross = t.get("macd_cross") or 0
            bits.append("MACD " + state + ("金叉" if cross > 0 else "死叉" if cross < 0 else ""))
        if t.get("kdj_k") is not None:
            cross = t.get("kdj_cross") or 0
            bits.append(f"KDJ K{t['kdj_k']:.0f}/D{t['kdj_d']:.0f}/J{t['kdj_j']:.0f}"
                        + ("金叉" if cross > 0 else "死叉" if cross < 0 else ""))
        if t.get("adx") is not None:
            bits.append(f"ADX {t['adx']:.0f} (+DI {t.get('pdi') or 0:.0f}"
                        f"/-DI {t.get('ndi') or 0:.0f})")
        if t.get("cci") is not None:
            bits.append(f"CCI {t['cci']:+.0f}")
        if t.get("wr") is not None:
            bits.append(f"WR {t['wr']:.0f}")
        if t.get("trix") is not None:
            bits.append(f"TRIX {t['trix'] * 100:+.2f}%")
        if t.get("vol_ratio") is not None:
            bits.append(f"量均线 {t['vol_ratio']:.2f}")
        if bits:
            add("muted", "技术指标：" + " · ".join(bits))

    add("h", "风险提示")
    add("warn", "区间基于均线/ATR/支撑压力估算；若放量跌破止损或出现重大利空，应放弃计划。")
    add("warn", "本评价为研究参考，不构成投资建议；个股/ETF/加密均可能大幅波动。")
    return lines


# ---------------------------------------------------------------------------
# 公告消息: 东方财富 A股公告 + 利好/利空关键词标注
# ---------------------------------------------------------------------------

ANNOUNCE_HDR = {"User-Agent": UA["User-Agent"], "Referer": "https://data.eastmoney.com/"}
ANNOUNCE_URL = ("https://np-anotice-stock.eastmoney.com/api/security/ann"
                "?sr=-1&page_size={size}&page_index=1&ann_type=A&client_source=web&stock_list={code}")
ANNOUNCE_DETAIL = "https://data.eastmoney.com/notices/detail/{code}/{art_code}.html"
# 备用: 新浪个股公告页(GBK HTML 列表)
SINA_ANNOUNCE_URL = ("https://vip.stock.finance.sina.com.cn/corp/go.php/"
                     "vCB_AllBulletin/stockid/{code}.phtml")
SINA_ANNOUNCE_BASE = "https://vip.stock.finance.sina.com.cn"
_SINA_ANNOUNCE_RE = re.compile(
    r"(\d{4}-\d{2}-\d{2})&nbsp;\s*<a[^>]*href=['\"]([^'\"]+)['\"][^>]*>(.*?)</a>", re.S)
_TAG_RE = re.compile(r"<[^>]+>")

# 利好/利空关键词(基于公告/资讯标题的启发式判定, 仅供参考; 先判利空再判利好以处理"终止回购"等)
NEWS_NEGATIVE = (
    "减持", "预亏", "亏损", "立案", "处罚", "诉讼", "质押", "减值", "退市",
    "监管", "问询", "警示", "终止", "违约", "解禁", "辞职", "冻结", "调查",
    "谴责", "责令", "更正", "下调", "风险", "不及预期", "闪崩", "暴跌", "停产",
    "downgrade", "cut", "miss", "lawsuit", "probe", "investigation", "recall",
    "layoff", "warning", "plunge", "slump", "decline", "loss", "fraud",
    "bankruptcy", "default", "halt", "delisted", "sell-off", "bearish", "weak",
)
NEWS_POSITIVE = (
    "回购", "增持", "中标", "签约", "预增", "扭亏", "分红", "派息", "股权激励",
    "收购", "重组", "涨价", "获批", "战略合作", "签订", "突破", "超预期", "新高", "强劲",
    "upgrade", "beat", "surge", "rally", "buyback", "dividend", "raises",
    "record", "growth", "profit", "approval", "partnership", "acquisition",
    "bullish", "strong", "jump", "gain", "outperform",
)

_ANNOUNCE_CACHE = {}
_ANNOUNCE_TTL = 300.0   # 公告静态, 缓存 5 分钟

# 自选盯盘表可点击排序的数值列
WATCH_NUMERIC_COLS = ("price", "change", "pct", "pct_prev", "delta", "open", "high", "low",
                      "prev", "volume")


def classify_announcement(title):
    """按公告标题关键词标注影响: 利好 / 利空 / 中性。启发式, 仅作参考。"""
    t = title or ""
    tl = t.lower()
    for kw in NEWS_NEGATIVE:
        if kw.lower() in tl:
            return "利空"
    for kw in NEWS_POSITIVE:
        if kw.lower() in tl:
            return "利好"
    return "中性"


def _fetch_sina_announcements(code, size=60):
    """新浪个股公告列表(东财公告接口不可用时兜底)。返回 [] 表示失败/无数据。"""
    if not re.fullmatch(r"\d{6}", str(code or "")):
        return []
    hdr = {"User-Agent": UA["User-Agent"], "Referer": "https://vip.stock.finance.sina.com.cn/"}
    raw = _http(SINA_ANNOUNCE_URL.format(code=code), hdr, timeout=8)
    text = raw.decode("gbk", "replace")
    out = []
    for date, href, title in _SINA_ANNOUNCE_RE.findall(text):
        title = _TAG_RE.sub("", title).replace("&nbsp;", " ").strip()
        if not title:
            continue
        url = href if href.startswith("http") else SINA_ANNOUNCE_BASE + href
        out.append({
            "date": date,
            "title": title,
            "art_code": url,
            "impact": classify_announcement(title),
        })
        if len(out) >= size:
            break
    return out


def fetch_announcements(code, size=60):
    """A股公告: 东财(主) -> 新浪公告页(备用)。
    返回 list[dict(date, title, art_code, impact)], 带 TTL 缓存。
    code 为 6 位数字 A股代码(如 600519)。art_code 为 http 开头时即完整详情链接。"""
    now = time.time()
    hit = _ANNOUNCE_CACHE.get(code)
    if hit and now - hit[0] < _ANNOUNCE_TTL:
        return hit[1]
    out = []
    try:
        data = _http_json(ANNOUNCE_URL.format(size=size, code=code),
                          ANNOUNCE_HDR, timeout=8)
        for it in (data.get("data") or {}).get("list") or []:
            title = it.get("title") or ""
            out.append({
                "date": (it.get("notice_date") or "")[:10],
                "title": title,
                "art_code": it.get("art_code") or "",
                "impact": classify_announcement(title),
            })
    except Exception:
        pass
    if not out:
        try:
            out = _fetch_sina_announcements(code, size)
        except Exception:
            out = []
    # 空结果只缓存 60 秒, 便于接口恢复后尽快刷新
    _ANNOUNCE_CACHE[code] = ((now if out else now - _ANNOUNCE_TTL + 60.0), out)
    return out


# ---------------------------------------------------------------------------
# 24小时消息面: 东方财富个股资讯(三市场) + 利好/利空标注
# ---------------------------------------------------------------------------

NEWS_LIST_HDR = {"User-Agent": UA["User-Agent"], "Referer": "https://quote.eastmoney.com/"}
NEWS_LIST_URL = ("https://np-listapi.eastmoney.com/comm/web/getListInfo"
                 "?client=web&mTypeAndCode={code}&type=1&pageSize={size}&pageIndex=1")
NEWS_WINDOW_H = 24.0        # 消息面时间窗(小时)

_STOCK_NEWS_CACHE = {}      # em_code -> (ts, items24h, stats)
_STOCK_NEWS_TTL = 600.0     # 资讯列表缓存 10 分钟


def em_news_code(mkt, disp, qt_code=""):
    """东财个股资讯的市场代码: 1=沪 0=深/北 116=港 105/106/107=美股(按交易所)。
    美股交易所从行情完整代码后缀判断(.OQ纳斯达克/.N纽交所/.A美交所)。"""
    if mkt == "sh":
        return "1." + disp
    if mkt == "hk":
        return "116." + disp
    if mkt == "us":
        suf = (qt_code or "").upper()
        if suf.endswith(".N"):
            return "106." + disp
        if suf.endswith(".A"):
            return "107." + disp
        return "105." + disp
    return "0." + disp                     # sz / bj


def _parse_dt(s):
    """'2026-08-27 14:07:28' -> 本地时间戳; 解析失败返回 None。"""
    try:
        return time.mktime(time.strptime(s, "%Y-%m-%d %H:%M:%S"))
    except (TypeError, ValueError):
        return None


def _fetch_tencent_stock_news(mkt, disp, qt_code="", size=40):
    """腾讯个股资讯(东财资讯接口不可用时兜底): 近 24h 条目 [{time,title,url,impact}]。
    接口: type=2 为新闻流(带 time), type=1 为研报(一般非当日, 不取)。"""
    if mkt == "us":
        sym = "us" + (disp or "").upper()
    else:
        sym = mkt + disp
    url = ("https://proxy.finance.qq.com/ifzqgtimg/appstock/news/info/search"
           f"?symbol={sym}&type=2&page=1&n={max(1, int(size))}")
    hdr = {"User-Agent": UA["User-Agent"], "Referer": "https://gu.qq.com/"}
    data = _http_json(url, hdr, timeout=8)
    data = data.get("data") or {}
    lst = data.get("data") if isinstance(data, dict) else None
    if not isinstance(lst, list):
        lst = data.get("list") if isinstance(data, dict) else []
    now = time.time()
    out = []
    for it in lst or []:
        t = str(it.get("time") or it.get("create_time") or "")[:19]
        ts = _parse_dt(t)
        if ts is None or not (0 <= now - ts <= NEWS_WINDOW_H * 3600):
            continue
        title = (it.get("title") or "").strip()
        if not title:
            continue
        out.append({"time": t[5:16], "title": title,
                    "url": it.get("url") or "",
                    "impact": classify_announcement(title)})
    return out


def fetch_stock_news(mkt, disp, qt_code="", size=40):
    """个股资讯: 东财(主) -> 腾讯资讯(备用)。取最近 size 条, 过滤出近 24h 内条目并标注利好/利空。
    返回 (items24h, stats): items=[{time,title,url,impact}], stats={n_pos,n_neg}。带 10 分钟 TTL 缓存。"""
    key = em_news_code(mkt, disp, qt_code)
    now = time.time()
    hit = _STOCK_NEWS_CACHE.get(key)
    if hit and now - hit[0] < _STOCK_NEWS_TTL:
        return hit[1], hit[2]
    items = []
    stats = {"n_pos": 0, "n_neg": 0}
    try:
        data = _http_json(NEWS_LIST_URL.format(code=key, size=size),
                          NEWS_LIST_HDR, timeout=8)
        for it in (data.get("data") or {}).get("list") or []:
            t = str(it.get("Art_ShowTime") or "")[:19]
            ts = _parse_dt(t)
            if ts is None or not (0 <= now - ts <= NEWS_WINDOW_H * 3600):
                continue
            impact = classify_announcement(it.get("Art_Title") or "")
            if impact == "利好":
                stats["n_pos"] += 1
            elif impact == "利空":
                stats["n_neg"] += 1
            items.append({"time": t[5:16], "title": it.get("Art_Title") or "",
                          "url": it.get("Art_Url") or "", "impact": impact})
    except Exception:
        pass
    if not items:
        try:
            items = _fetch_tencent_stock_news(mkt, disp, qt_code, size)
            for it in items:
                if it["impact"] == "利好":
                    stats["n_pos"] += 1
                elif it["impact"] == "利空":
                    stats["n_neg"] += 1
        except Exception:
            items = []
    # 空结果只缓存 2 分钟, 便于接口恢复后尽快刷新
    _STOCK_NEWS_CACHE[key] = ((now if items else now - _STOCK_NEWS_TTL + 120.0), items, stats)
    return items, stats


# ---------------------------------------------------------------------------
# 7x24 全球快讯: 新浪财经直播
# ---------------------------------------------------------------------------

ZB_URL = ("https://zhibo.sina.com.cn/api/zhibo/feed?page=1&page_size={n}"
          "&zhibo_id=152&tag_id=0&dire=f&dpc=1")
ZB_HDR = {"User-Agent": UA["User-Agent"], "Referer": "https://finance.sina.com.cn/7x24/"}
# 备用: 东方财富 7x24 快讯(返回 var ajaxResult={...} 形式的 JS 文本)
EM_KUAIXUN_URL = "https://newsapi.eastmoney.com/kuaixun/v1/getlist_102_ajaxResult_{n}_1_.html"
EM_KUAIXUN_HDR = {"User-Agent": UA["User-Agent"], "Referer": "https://kuaixun.eastmoney.com/"}


def _fetch_em_flash_news(n=50):
    n = max(1, min(int(n), 100))
    raw = _http(EM_KUAIXUN_URL.format(n=n), EM_KUAIXUN_HDR, timeout=8)
    text = raw.decode("utf-8", "replace")
    a, b = text.find("{"), text.rfind("}")
    if a < 0 or b <= a:
        return []
    data = json.loads(text[a:b + 1])
    out = []
    for it in data.get("LivesList") or []:
        title = (it.get("title") or "").strip()
        digest = (it.get("digest") or "").strip()
        txt = title or digest
        if not txt:
            continue
        out.append({"time": str(it.get("showtime") or "")[5:16],
                    "text": txt, "url": it.get("url_w") or "",
                    "impact": classify_announcement(txt)})
        if len(out) >= n:
            break
    return out


def fetch_flash_news(n=50):
    """7x24 财经快讯(最新 n 条, 新->旧): list[dict(time,text,impact,url)]。
    新浪直播(主) -> 东方财富快讯(备用)。均失败返回 []。"""
    out = []
    try:
        data = _http_json(ZB_URL.format(n=n), ZB_HDR, timeout=8)
        feed = ((data.get("result") or {}).get("data") or {}).get("feed") or {}
        for it in feed.get("list") or []:
            text = (it.get("rich_text") or "").strip()
            if not text:
                continue
            out.append({"time": str(it.get("create_time") or "")[5:16],
                        "text": text, "url": it.get("docurl") or "",
                        "impact": classify_announcement(text)})
    except Exception:
        out = []
    if not out:
        try:
            out = _fetch_em_flash_news(n)
        except Exception:
            out = []
    return out


def fmt_news(r):
    """选股器「24h消息」列: 利好N·利空M / 无 / --。"""
    p, n = r.get("news_pos"), r.get("news_neg")
    if p is None and n is None:
        return "--"
    if not p and not n:
        return "无"
    if p and n:
        return f"利好{p}·利空{n}"
    return f"利好{p}" if p else f"利空{n}"


# ---------------------------------------------------------------------------
# 问财选股: 同花顺 iwencai 自然语言筛选 (纯标准库直连, 零依赖)
# ---------------------------------------------------------------------------
# 2026 年起同花顺旧接口 /customized/chart/get-robot-data 被 WAF 一律 403
# (pywencai 0.13.1 仍调旧接口, 已不可用); 这里直连新版网页接口(表单 POST),
# 只需浏览器登录 cookie(匿名请求 403):
#   打开 www.iwencai.com -> F12 -> 控制台执行 copy(document.cookie) -> 粘贴到问财页 Cookie 框
# ---------------------------------------------------------------------------

_WENCAI_URL = "https://www.iwencai.com/unifiedwap/unified-wap/v2/result/get-robot-data"
_WENCAI_PAGE_URL = "https://www.iwencai.com/gateway/landing/getdata"
_WENCAI_UA = ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
              "(KHTML, like Gecko) Chrome/126.0.0.0 Safari/537.36")
_WENCAI_MAX_ROWS = 300      # 与界面一致: 最多取 3 页(每页 100 条)
# 结果表固定附带的两列: 每次查询在问题末尾追加「所属同花顺行业、所属概念」(用户已写过的
# 不重复追加)。问财把这两个词识别为展示字段, 只多返回对应两列数据, 不改变筛选条件与条数;
# 预设与输入框里显示的仍是用户自己的条件, 不显示追加部分
_WENCAI_EXTRA_FIELDS = ("所属同花顺行业", "所属概念")


def _wencai_question(query):
    """把用户输入的问题补上行业/概念展示字段后发给问财(界面/预设里看到的仍是原条件)。"""
    q = (query or "").strip()
    if not q:
        return q
    add = [f for f in _WENCAI_EXTRA_FIELDS if f not in q]
    if not add:
        return q
    return q.rstrip("。？?！!；;，,") + "，" + "，".join(add)


def _wencai_post(url, fields, cookie, timeout=20):
    """表单 POST 到 iwencai(国内直连, 不走系统代理); 返回解析后的 JSON dict。"""
    global _DIRECT_OPENER
    body = urllib.parse.urlencode(fields).encode("utf-8")
    headers = {
        "User-Agent": _WENCAI_UA,
        "Accept": "application/json, text/plain, */*",
        "Accept-Language": "zh-CN,zh;q=0.9",
        "Content-Type": "application/x-www-form-urlencoded; charset=UTF-8",
        "Origin": "https://www.iwencai.com",
        "Referer": "https://www.iwencai.com/",
        "Cookie": cookie,
    }
    req = urllib.request.Request(url, data=body, headers=headers, method="POST")
    if _DIRECT_OPENER is None:
        _DIRECT_OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}))
    with _DIRECT_OPENER.open(req, timeout=timeout) as r:
        raw = r.read()
    try:
        return json.loads(raw.decode("utf-8", "replace"))
    except ValueError:
        raise RuntimeError("问财返回非 JSON 内容(可能被风控拦截/限流) · 请稍后再试")


def _wencai_parse_table(comp):
    """新股表格组件(xuangu_tableV1) -> (cols, rows)。数值列(DOUBLE等)的字符串值转 float。"""
    dd = comp.get("data") if isinstance(comp, dict) else None
    if not isinstance(dd, dict):
        return [], []
    keys, num = [], []
    for c in dd.get("columns") or []:
        if isinstance(c, dict):
            keys.append(str(c.get("key") or c.get("index_name") or ""))
            num.append(str(c.get("type") or "STR").upper() in ("DOUBLE", "FLOAT", "LONG", "INT", "INTEGER"))
        else:
            keys.append(str(c))
            num.append(False)
    rows = []
    for rr in dd.get("datas") or []:
        if isinstance(rr, dict):
            vals = [rr.get(k) for k in keys]
        elif isinstance(rr, (list, tuple)):
            vals = list(rr)[:len(keys)]
        else:
            continue
        out = []
        for v, isnum in zip(vals, num):
            if isnum and isinstance(v, str):
                s = v.replace(",", "").strip()
                if s not in ("", "-", "--"):
                    try:
                        v = float(s)
                    except ValueError:
                        pass
            out.append(_wc_cell(v))
        rows.append(out)
    return keys, rows


def _wc_cell(v):
    """DataFrame 单元格 -> 可展示/可排序的纯量; NaN/None -> ""。"""
    if v is None:
        return ""
    if isinstance(v, float):
        if v != v:                      # NaN
            return ""
        return round(v, 4)
    if isinstance(v, int):
        return v
    if hasattr(v, "isoformat"):         # date / datetime
        return v.isoformat()[:10]
    return str(v)


def _wc_num(v):
    """尝试把单元格识别为数值; 失败返回 None。数字型字符串(如 '29.9692...')也识别,
    但不含小数点的纯数字串(可能是代码/日期)不转, 避免 '000625' 被破坏。"""
    if isinstance(v, (int, float)):
        return float(v)
    if isinstance(v, str) and "." in v:
        try:
            return float(v)
        except ValueError:
            pass
    return None


def _wc_disp(v):
    """单元格展示文本: 大数加千分位, 小数去尾零; 数字型字符串先转数值再格式化。"""
    if isinstance(v, str):
        f = _wc_num(v)
        if f is not None:
            v = f
    if isinstance(v, float):
        if abs(v) >= 1e5:
            return f"{v:,.0f}"
        s = f"{v:.3f}".rstrip("0").rstrip(".")
        return s if s not in ("", "-") else "0"
    return str(v)


def _wencai_find_table(payload):
    """从响应里找出表格组件: 返回 (comp, text_answer)。兼容两种结构:
    首查 v2/result/get-robot-data: data.answer[].txt[].content.components[]
    翻页 gateway/landing/getdata: answer.components[]"""
    text_answer = ""
    if not isinstance(payload, dict):
        return None, text_answer
    comps = []
    data = payload.get("data") if isinstance(payload.get("data"), dict) else {}
    ans_raw = payload.get("answer")
    ans_val = ans_raw if isinstance(ans_raw, (list, dict)) else data.get("answer")
    if isinstance(ans_val, dict):
        comps = [c for c in (ans_val.get("components") or []) if isinstance(c, dict)]
    elif isinstance(ans_val, list):
        for a in ans_val:
            if not isinstance(a, dict):
                continue
            if not text_answer and isinstance(a.get("text_answer"), str):
                text_answer = a["text_answer"].strip()
            for t in a.get("txt") or []:
                content = t.get("content") if isinstance(t, dict) else None
                if isinstance(content, dict):
                    comps += [c for c in (content.get("components") or []) if isinstance(c, dict)]
    for c in comps:
        d = c.get("data")
        if isinstance(d, dict) and isinstance(d.get("columns"), list) and isinstance(d.get("datas"), list):
            return c, text_answer
    return None, text_answer


def _wencai_rows_map(comp):
    """组件 rows(按列对齐的 list) + 总条数(meta.extra.row_count)。"""
    cols, rows = _wencai_parse_table(comp)
    meta = comp.get("data", {}).get("meta") if isinstance(comp.get("data"), dict) else None
    total = None
    if isinstance(meta, dict):
        extra = meta.get("extra") if isinstance(meta.get("extra"), dict) else {}
        for k in ("row_count", "code_count"):
            try:
                if extra.get(k) is not None:
                    total = int(extra[k])
                    break
            except (TypeError, ValueError):
                pass
    return cols, rows, total


def wencai_query(query, cookie=""):
    """执行问财自然语言查询, 返回 (cols, rows)。cols=list[str], rows=list[list]。
    失败抛 RuntimeError(中文原因)。应在后台线程调用(阻塞网络)。"""
    cookie = clean_wencai_cookie(cookie)
    if not cookie:
        raise RuntimeError("未填写问财 Cookie: 浏览器打开 www.iwencai.com 登录后 → F12 → 控制台执行 "
                           "copy(document.cookie) → 粘贴到上方 Cookie 输入框, 再点「查询」")
    _prob = wencai_cookie_problem(cookie)
    if _prob:
        raise RuntimeError(f"{_prob} · 请重新从浏览器复制完整 document.cookie(控制台执行 copy(document.cookie) "
                           f"整串复制, 不要手动选取屏幕上的部分文本)")
    fields = {
        "add_info": "{\"urp\":{\"scene\":1,\"company\":1,\"business\":1},\"contentType\":\"json\",\"searchInfo\":true}",
        "perpage": "100",
        "page": "1",
        "source": "Ths_iwencai_Xuangu",
        "log_info": "{\"input_type\":\"click\"}",
        "version": "2.0",
        "secondary_intent": "stock",
        "question": _wencai_question(query),
    }
    try:
        payload = _wencai_post(_WENCAI_URL, fields, cookie)
    except urllib.error.HTTPError as e:
        if e.code in (401, 403):
            raise RuntimeError(f"问财拒绝访问(HTTP {e.code}): Cookie 无效/过期, 或被同花顺限流 · "
                               f"稍等 1~2 分钟再试; 仍不行就重新登录 www.iwencai.com 复制完整 document.cookie")
        raise RuntimeError(f"问财请求失败(HTTP {e.code}) · 请稍后再试")
    except RuntimeError:
        raise               # _wencai_post 的「非 JSON」提示原样抛出
    except Exception as e:
        raise RuntimeError(f"问财请求失败({type(e).__name__}: {str(e)[:120]}) · 请检查网络后重试")
    if not isinstance(payload, dict):
        raise RuntimeError("问财返回格式异常(非 JSON 对象) · 可能被风控拦截, 请稍后再试")
    code = payload.get("status_code")
    if code not in (0, "0", None):
        raise RuntimeError(f"问财返回错误({code}): {str(payload.get('status_msg') or '')[:120]}")
    comp, text_answer = _wencai_find_table(payload)
    if comp is None:
        if text_answer:
            raise RuntimeError(f"问财未返回股票列表: {text_answer[:120]}")
        raise RuntimeError("问财未返回股票列表(换个条件描述试试, 如「今日涨幅大于4%」)")
    cols, rows, total = _wencai_rows_map(comp)
    if not rows:
        raise RuntimeError("问财无匹配结果(换个条件描述试试, 如「今日涨幅大于4%」)")
    # 翻页: 首查只返回 100 条; 响应里的 footer url 带着继续翻页所需的全部参数
    footer_url = ""
    try:
        cfg = comp.get("config") or {}
        footer_url = (((cfg.get("other_info") or {}).get("footer_info") or {}).get("url")) or ""
    except Exception:
        footer_url = ""
    seen = {tuple(r) for r in rows}
    page = 1
    while (total is None or len(rows) < total) and len(rows) < _WENCAI_MAX_ROWS and footer_url and page < 10:
        page += 1
        try:
            qs = urllib.parse.parse_qs(urllib.parse.urlsplit(footer_url).query, keep_blank_values=True)
            page_fields = {k: v[0] for k, v in qs.items() if v}
            page_fields["page"] = str(page)
            page_fields["perpage"] = "100"
            jj = _wencai_post(_WENCAI_PAGE_URL, page_fields, cookie)
            if not isinstance(jj, dict) or jj.get("status_code") not in (0, "0", None):
                break
            comp2, _ = _wencai_find_table(jj)
            if comp2 is None:
                break
            _c2, rows2, _t2 = _wencai_rows_map(comp2)
            rows2 = [r for r in rows2 if tuple(r) not in seen]
            if not rows2:
                break
            for r in rows2:
                seen.add(tuple(r))
            rows += rows2
        except Exception:
            break       # 翻页失败不报错, 保留已取到的行
    rows = rows[:_WENCAI_MAX_ROWS]
    # 代码/名称/行业/概念列提到最前, 便于阅读与右键操作
    front = [c for c in ("股票代码", "股票简称", "所属同花顺行业", "所属行业", "所属概念") if c in cols]
    if front:
        idx = [cols.index(c) for c in front]
        rest = [i for i in range(len(cols)) if i not in idx]
        order = idx + rest
        cols = [cols[i] for i in order]
        rows = [[r[i] for i in order] for r in rows]
    return cols, rows


def _wc_code_of(value):
    """问财代码列取 6 位 A股代码: '600519.SH' / '600519' -> '600519'。"""
    s = str(value or "")
    digits = "".join(ch for ch in s if ch.isdigit())
    return digits[:6] if len(digits) >= 6 else s


# ---------------------------------------------------------------------------
# 主窗口
# ---------------------------------------------------------------------------

def export_rows_csv(parent, title, default_name, headers, rows):
    """弹出保存对话框并写 UTF-8-BOM CSV(Excel 直接打开不乱码)。"""
    path = filedialog.asksaveasfilename(
        parent=parent, title=title, defaultextension=".csv",
        initialfile=default_name,
        filetypes=[("CSV 文件", "*.csv"), ("所有文件", "*.*")])
    if not path:
        return ""
    try:
        with open(path, "w", encoding="utf-8-sig", newline="") as f:
            w = csv.writer(f)
            w.writerow(headers)
            w.writerows(rows)
    except Exception as e:
        messagebox.showerror("导出失败", str(e), parent=parent)
        return ""
    return path


class FlowFrame(ttk.Frame):
    """按可用宽度自动换行的控件容器。

    用 place 按行定位(行与行之间列宽互不影响), 避免 grid 共用列宽把后面的
    控件 (例如「运行」) 挤出窗口右边界。容器高度随行数自动调整。
    """

    def __init__(self, master=None, padding=0, **kw):
        super().__init__(master, padding=padding, **kw)
        self._items = []
        self._last_width = 0
        self._pending = None
        self.bind("<Configure>", self._on_configure)

    def add(self, widget, padx=2):
        self._items.append((widget, padx))
        self._schedule()
        return widget

    def _schedule(self):
        if self._pending:
            try:
                self.after_cancel(self._pending)
            except Exception:
                pass
        self._pending = self.after(30, self._reflow)

    def _on_configure(self, event):
        if abs(event.width - self._last_width) >= 8:
            self._schedule()

    def _reflow(self):
        self._pending = None
        width = self.winfo_width()
        if width <= 1:
            return
        self._last_width = width
        # 扣掉容器自身左右 padding, 避免第一行最后一项贴出边界
        try:
            pad = self.cget("padding")
            if isinstance(pad, (tuple, list)):
                px = int(float(pad[0])) + int(float(pad[1] if len(pad) > 1 else pad[0]))
            else:
                px = int(float(pad)) * 2
        except Exception:
            px = 0
        avail = max(200, width - px)
        x = y = row_h = 0
        for w, pad in self._items:
            if not w.winfo_exists():
                continue
            rw = max(1, w.winfo_reqwidth())
            rh = max(1, w.winfo_reqheight())
            if isinstance(pad, (tuple, list)):
                pl = pad[0] if len(pad) > 0 else 0
                pr = pad[1] if len(pad) > 1 else pl
            else:
                pl = pr = pad
            span = rw + pl + pr
            if x > 0 and x + span > avail:
                y += row_h + 2
                x = 0
                row_h = 0
            w.place(x=x + pl, y=y + 1)
            x += span
            row_h = max(row_h, rh)
        total_h = y + row_h + 2
        if int(self.cget("height") or 0) != total_h:
            self.configure(height=total_h)


class StockMonitorApp:
    def __init__(self, root):
        self.root = root
        root.title("A股·ETF·港股·美股·加密 行情监控 + 选股/评估 (延时行情)")
        # 窗口尺寸自适应屏幕可用区域(含高 DPI 缩放), 避免超出屏幕导致按钮看不到
        try:
            sw, sh = root.winfo_screenwidth(), root.winfo_screenheight()
            w = min(1420, max(900, sw - 80))
            h = min(760, max(560, sh - 120))
            x = max(0, (sw - w) // 2)
            y = max(0, (sh - h) // 2 - 20)
            root.geometry(f"{w}x{h}+{x}+{y}")
            root.minsize(min(900, sw), min(560, sh - 80))
        except Exception:
            root.geometry("1420x760")

        self._stop = False
        self._queue = queue.Queue()
        self._refresh_event = threading.Event()
        self._lock = threading.Lock()
        self._add_queue = queue.Queue()   # 新增自选立即单只抓取的行情, 不等下一轮全量刷新
        self._add_inflight = set()
        self._added_quotes = {}           # sym -> (data, market), 主循环尚未接管前先顶用
        self._screen_busy = False
        self._screen_queue = queue.Queue()

        self.watchlist = []
        self.index_results = {}
        self.stock_results = {}      # symbol -> (data, market)
        self.last_update = ""
        self.quote_source = ""
        self.cn_color = True

        # 选股器状态
        self.screen_rows = []        # 过滤+排序后的完整结果
        self.screen_page = 0
        self.screen_page_size = 50

        # 自选盯盘排序状态(按市场页分别记录)与当前页
        self.watch_sort = {}         # page_key -> (col, desc)
        self.watch_page = "all"
        # 表格行拖动排序状态(按 Treeview 实例保存: 自选自选分页 / 因子筛选结果)
        self._drag_states = {}

        # 选股器排序状态(表头点击)
        self.screen_sort_col = None
        self.screen_sort_desc = False

        # 因子选股状态
        self._factor_busy = False
        self._factor_cancel = threading.Event()
        self._factor_queue = queue.Queue()
        self._eval_busy = False
        self._eval_queue = queue.Queue()
        self._eval_last_code = ""
        self._eval_last_report = ""
        self._eval_last_lines = []
        self.factor_rows = []
        self.factor_stats = []
        self.factor_meta = {}
        self.factor_wf = {}
        self.factor_vol_stats = {}
        self.factor_calibration = []
        self.factor_sort_col = None
        self.factor_sort_desc = True
        self.factor_stat_sort_col = None
        self.factor_stat_sort_desc = True
        # 币安交易
        self._bn_queue = queue.Queue()
        self._bn_busy = False
        self.bn_client = None
        self.bn_plan = []
        self._bn_live_busy = False
        self._bn_live_err = 0
        self._bn_live_job = None

        self._load_config()
        self._build_ui()
        self._start_worker()
        self.root.after(250, self._screen_pump)
        self.root.after(300, self._factor_pump)
        self.root.after(350, self._eval_pump)
        self.root.after(400, self._bn_pump)
        root.protocol("WM_DELETE_WINDOW", self._on_close)
        root.report_callback_exception = self._on_ui_error

    def _on_ui_error(self, exc, val, tb):
        _LOG.error("界面回调异常", exc_info=(exc, val, tb))
        try:
            messagebox.showerror("运行错误", f"{exc.__name__}: {val}",
                                 parent=self.root)
        except Exception:
            pass

    # ---------------- 配置 ----------------
    def _load_config(self):
        _legacy_ck = ""
        try:
            with open(CONFIG_FILE, "r", encoding="utf-8") as f:
                cfg = json.load(f)
            self.watchlist = [str(t).upper() for t in cfg.get("watchlist", DEFAULT_WATCHLIST)]
            self.interval = int(cfg.get("interval", 1))
            self.cn_color = bool(cfg.get("cn_color", True))
            _wp = str(cfg.get("watch_page", "all"))
            self.watch_page = _wp if _wp in {k for k, _ in WATCH_PAGES} else "all"
            self.screen_market = str(cfg.get("screen_market", "a"))
            if self.screen_market not in ("a", "us", "etf"):
                self.screen_market = "a"
            self.wencai_cookie = load_wencai_cookie()
            _legacy_ck = str(cfg.get("wencai_cookie", "") or "").strip()
            if not self.wencai_cookie and _legacy_ck:
                # 旧版 config 里带着 cookie: 用旧值, 稍后迁移到本地 wencai_cookie.local
                self.wencai_cookie = _legacy_ck
            self.wencai_last_query = str(cfg.get("wencai_last_query", ""))

            def _ci(key, default, lo, hi):
                try:
                    return max(lo, min(hi, int(cfg.get(key, default))))
                except (TypeError, ValueError):
                    return default

            def _cf(key, default, lo, hi):
                try:
                    return max(lo, min(hi, float(cfg.get(key, default))))
                except (TypeError, ValueError):
                    return default

            self.factor_limit = _ci("factor_limit", 300, 50, 800)
            self.factor_lookback = _ci("factor_lookback", 250, 80, 300)
            self.factor_horizon = 5 if cfg.get("factor_horizon") == 5 else 1
            self.factor_threshold = _cf("factor_threshold", 60.0, 0.0, 100.0)
            self.factor_exclude_st = bool(cfg.get("factor_exclude_st", True))
            self.factor_exclude_limit = bool(cfg.get("factor_exclude_limit", True))
            self.factor_neutralize = bool(cfg.get("factor_neutralize", True))
            _ma = str(cfg.get("factor_ma", "全部"))
            _ma = {"上20": "站上MA20", "下20": "跌破MA20"}.get(_ma, _ma)
            _valid = ("全部", "站上MA5", "跌破MA5", "站上MA10", "跌破MA10",
                      "站上MA20", "跌破MA20", "站上MA60", "跌破MA60")
            self.factor_ma = _ma if _ma in _valid else "全部"
            _vol = str(cfg.get("factor_vol", "全部"))
            _vvalid = ("全部", "≈1倍(0.8~1.2)", "0.5~1.5倍",
                       "放量≥1.5倍", "放量≥2倍", "放量≥3倍", "缩量≤0.8倍")
            self.factor_vol = _vol if _vol in _vvalid else "全部"
            _fm = str(cfg.get("factor_market", "all"))
            self.factor_market = _fm if _fm in ("a", "etf", "crypto", "us", "all") else "all"
            self.factor_show_n = _ci("factor_show_n", 50, 20, 100)
        except Exception:
            self.watchlist = list(DEFAULT_WATCHLIST)
            self.interval = 1
            self.cn_color = True
            self.watch_page = "all"
            self.screen_market = "a"
            self.wencai_cookie = load_wencai_cookie()
            self.wencai_last_query = ""
            self.factor_limit = 300
            self.factor_lookback = 250
            self.factor_horizon = 1
            self.factor_threshold = 60.0
            self.factor_exclude_st = True
            self.factor_exclude_limit = True
            self.factor_neutralize = True
            self.factor_ma = "全部"
            self.factor_vol = "全部"
            self.factor_market = "all"
            self.factor_show_n = 50
        self.interval = max(1, min(3600, self.interval))
        # 旧版把问财 cookie 写在 config 里: 迁移到本地 wencai_cookie.local, 并从 config/.bak 中清掉
        if _legacy_ck and self.wencai_cookie:
            if not load_wencai_cookie():
                save_wencai_cookie(self.wencai_cookie)
            if load_wencai_cookie():
                self._drop_cookie_from_file(CONFIG_FILE)
                self._drop_cookie_from_file(CONFIG_FILE + ".bak")

    def _drop_cookie_from_file(self, path):
        """去掉旧配置文件中残留的 wencai_cookie 字段(其余内容原样保留)。"""
        try:
            with open(path, "r", encoding="utf-8") as f:
                d = json.load(f)
            if isinstance(d, dict) and "wencai_cookie" in d:
                d.pop("wencai_cookie", None)
                with open(path, "w", encoding="utf-8") as f:
                    json.dump(d, f, ensure_ascii=False, indent=2)
        except Exception:
            pass

    def _save_config(self):
        try:
            # 覆盖前留一份备份, 便于误操作/异常后恢复自选列表
            if os.path.exists(CONFIG_FILE):
                try:
                    shutil.copyfile(CONFIG_FILE, CONFIG_FILE + ".bak")
                except Exception:
                    pass
            # 问财 cookie 单独存本地 wencai_cookie.local, 不写入 config(避免随仓库同步)
            save_wencai_cookie(getattr(self, "wencai_cookie", ""))
            with open(CONFIG_FILE, "w", encoding="utf-8") as f:
                json.dump({"watchlist": self.watchlist, "interval": self.interval,
                           "cn_color": self.cn_color,
                           "watch_page": getattr(self, "watch_page", "all"),
                           "screen_market": getattr(self, "screen_market", "a"),
                           "wencai_last_query": getattr(self, "wencai_last_query", ""),
                           "factor_limit": getattr(self, "factor_limit", 300),
                           "factor_lookback": getattr(self, "factor_lookback", 250),
                           "factor_horizon": getattr(self, "factor_horizon", 1),
                           "factor_threshold": getattr(self, "factor_threshold", 60.0),
                           "factor_exclude_st": getattr(self, "factor_exclude_st", True),
                           "factor_exclude_limit": getattr(self, "factor_exclude_limit", True),
                           "factor_neutralize": getattr(self, "factor_neutralize", False),
                           "factor_ma": getattr(self, "factor_ma", "全部"),
                           "factor_vol": getattr(self, "factor_vol", "全部"),
                           "factor_market": getattr(self, "factor_market", "a"),
                           "factor_show_n": getattr(self, "factor_show_n", 50)},
                          f, ensure_ascii=False, indent=2)
        except Exception as e:
            _LOG.warning("配置保存失败: %s", e)

    def _up_color(self):
        if self.cn_color:
            return COLOR_UP_DEFAULT, COLOR_DOWN_DEFAULT
        return COLOR_DOWN_DEFAULT, COLOR_UP_DEFAULT

    # ---------------- UI 骨架 ----------------
    def _apply_theme(self, style):
        """币安风格深色主题: #0B0E11 底 + #F0B90B 强调色。"""
        style.theme_use("clam")
        self.root.configure(bg=BG_ROOT)
        self.root.option_add("*TCombobox*Listbox.background", BG_CARD)
        self.root.option_add("*TCombobox*Listbox.foreground", FG_TEXT)
        self.root.option_add("*TCombobox*Listbox.selectBackground", ACCENT)
        self.root.option_add("*TCombobox*Listbox.selectForeground", BG_ROOT)
        style.configure(".", background=BG_ROOT, foreground=FG_TEXT,
                        fieldbackground=BG_CARD, bordercolor=BORDER,
                        lightcolor=BG_PANEL, darkcolor=BG_PANEL,
                        troughcolor=BG_PANEL, focuscolor=ACCENT,
                        font=("Microsoft YaHei", 9))
        style.configure("TFrame", background=BG_ROOT)
        style.configure("Card.TFrame", background=BG_PANEL)
        style.configure("TLabel", background=BG_ROOT, foreground=FG_TEXT)
        style.configure("Muted.TLabel", background=BG_ROOT, foreground=FG_MUTED)
        style.configure("TButton", background=BG_CARD, foreground=FG_TEXT,
                        bordercolor=BORDER, focuscolor=BG_CARD,
                        padding=(10, 4), relief="flat")
        style.map("TButton",
                  background=[("active", BG_HOVER), ("disabled", BG_PANEL)],
                  foreground=[("disabled", FG_MUTED)])
        style.configure("Accent.TButton", background=ACCENT, foreground="#0B0E11",
                        bordercolor=ACCENT, focuscolor=ACCENT,
                        font=("Microsoft YaHei", 9, "bold"))
        style.map("Accent.TButton",
                  background=[("active", ACCENT_HOVER), ("disabled", "#5E4E0C")],
                  foreground=[("disabled", "#B8A15A")])
        style.configure("TEntry", fieldbackground=BG_CARD, foreground=FG_TEXT,
                        insertcolor=FG_TEXT, bordercolor=BORDER,
                        lightcolor=BG_CARD, darkcolor=BG_CARD, padding=3)
        style.map("TEntry", bordercolor=[("focus", ACCENT)])
        style.configure("TCombobox", fieldbackground=BG_CARD, background=BG_CARD,
                        foreground=FG_TEXT, arrowcolor=FG_MUTED,
                        bordercolor=BORDER, padding=3)
        style.map("TCombobox",
                  fieldbackground=[("readonly", BG_CARD)],
                  foreground=[("readonly", FG_TEXT)],
                  selectbackground=[("readonly", BG_CARD)],
                  selectforeground=[("readonly", FG_TEXT)],
                  arrowcolor=[("active", ACCENT)])
        style.configure("TSpinbox", fieldbackground=BG_CARD, foreground=FG_TEXT,
                        arrowcolor=FG_MUTED, bordercolor=BORDER)
        style.configure("TCheckbutton", background=BG_ROOT, foreground=FG_TEXT,
                        indicatorcolor=BG_CARD, focuscolor=BG_ROOT)
        style.map("TCheckbutton",
                  background=[("active", BG_ROOT)],
                  foreground=[("active", FG_TEXT)],
                  indicatorcolor=[("selected", ACCENT)])
        style.configure("TNotebook", background=BG_ROOT, bordercolor=BORDER,
                        tabmargins=(8, 6, 8, 0))
        style.configure("TNotebook.Tab", background=BG_PANEL, foreground=FG_MUTED,
                        padding=(18, 8), bordercolor=BORDER)
        style.map("TNotebook.Tab",
                  background=[("selected", BG_CARD), ("active", BG_HOVER)],
                  foreground=[("selected", ACCENT), ("active", FG_TEXT)])
        style.configure("Treeview", background=BG_PANEL, fieldbackground=BG_PANEL,
                        foreground=FG_TEXT, bordercolor=BORDER, rowheight=25,
                        font=("Microsoft YaHei", 9))
        style.map("Treeview",
                  background=[("selected", BG_HOVER)],
                  foreground=[("selected", FG_TEXT)])
        style.configure("Treeview.Heading", background=BG_CARD, foreground=FG_MUTED,
                        bordercolor=BORDER, relief="flat",
                        font=("Microsoft YaHei", 9, "bold"), padding=(4, 6))
        style.map("Treeview.Heading",
                  background=[("active", BG_HOVER)],
                  foreground=[("active", FG_TEXT)])
        # 自选分市场页面标签(胶囊按钮风格)
        style.configure("PageTab.TLabel", background=BG_CARD, foreground=FG_MUTED,
                        bordercolor=BORDER, relief="flat", padding=(12, 4),
                        font=("Microsoft YaHei", 9))
        style.map("PageTab.TLabel",
                  background=[("active", BG_HOVER)],
                  foreground=[("active", FG_TEXT)])
        style.configure("PageTabOn.TLabel", background=ACCENT, foreground="#0B0E11",
                        bordercolor=ACCENT, relief="flat", padding=(12, 4),
                        font=("Microsoft YaHei", 9, "bold"))
        style.configure("Vertical.TScrollbar", background=BG_CARD, troughcolor=BG_ROOT,
                        arrowcolor=FG_MUTED, bordercolor=BG_ROOT)
        style.configure("Horizontal.TScrollbar", background=BG_CARD, troughcolor=BG_ROOT,
                        arrowcolor=FG_MUTED, bordercolor=BG_ROOT)
        style.configure("TLabelframe", background=BG_ROOT, foreground=FG_MUTED,
                        bordercolor=BORDER)
        style.configure("TLabelframe.Label", background=BG_ROOT, foreground=FG_MUTED)
        style.configure("TPanedwindow", background=BG_ROOT)
        style.configure("TPanedwindow.Sash", background=BORDER)

    def _build_ui(self):
        style = ttk.Style()
        self._apply_theme(style)
        hdr = ttk.Frame(self.root, padding=(16, 8, 16, 2))
        hdr.pack(fill="x")
        ttk.Label(hdr, text="FINA", font=("Segoe UI", 15, "bold"),
                  foreground=ACCENT).pack(side="left")
        ttk.Label(hdr, text="  行情监控 · 选股 · 因子研究",
                  foreground=FG_MUTED).pack(side="left")
        ttk.Label(hdr, text="延时行情 · 仅供研究，不构成投资建议",
                  foreground=FG_MUTED).pack(side="right")
        nb = ttk.Notebook(self.root)
        nb.pack(fill="both", expand=True)
        self.nb = nb
        self.tab_watch = ttk.Frame(nb)
        self.tab_screen = ttk.Frame(nb)
        self.tab_factor = ttk.Frame(nb)
        self.tab_eval = ttk.Frame(nb)
        self.tab_binance = ttk.Frame(nb)
        self.tab_feed = ttk.Frame(nb)
        self.tab_wencai = ttk.Frame(nb)
        nb.add(self.tab_watch, text="  自选盯盘  ")
        nb.add(self.tab_screen, text="  选股器(A股)  ")
        nb.add(self.tab_factor, text="  因子选股  ")
        nb.add(self.tab_eval, text="  综合评估  ")
        nb.add(self.tab_binance, text="  币安交易  ")
        nb.add(self.tab_feed, text="  7x24快讯  ")
        nb.add(self.tab_wencai, text="  问财选股  ")
        self._build_watch_tab()
        self._build_screen_tab()
        self._build_factor_tab()
        self._build_eval_tab()
        self._build_binance_tab()
        self._build_feed_tab()
        self._build_wencai_tab()

    # ================ 自选盯盘 ================
    def _build_watch_tab(self):
        # 顶部指数条
        idx_frame = FlowFrame(self.tab_watch, padding=(8, 6))
        idx_frame.pack(fill="x")
        self.index_vars = {}
        self.index_labels = {}
        for name, tcode in INDEXES:
            box = ttk.Frame(idx_frame)
            ttk.Label(box, text=name, font=("Microsoft YaHei", 9)).pack(anchor="w")
            v = tk.StringVar(value="--")
            self.index_vars[name] = v
            lbl = ttk.Label(box, textvariable=v, font=("Consolas", 14, "bold"))
            lbl.pack(anchor="w")
            self.index_labels[name] = lbl
            idx_frame.add(box, padx=10)

        # 控制栏
        ctrl = FlowFrame(self.tab_watch, padding=(8, 4))
        ctrl.pack(fill="x")
        ctrl.add(ttk.Label(ctrl, text="自选股(美股/A股/港股):"))
        self.add_var = tk.StringVar()
        entry = ttk.Entry(ctrl, textvariable=self.add_var, width=30)
        ctrl.add(entry, padx=4)
        entry.bind("<Return>", lambda e: self._add_symbols())
        ctrl.add(ttk.Button(ctrl, text="添加", command=self._add_symbols,
                            style="Accent.TButton"))
        ctrl.add(ttk.Button(ctrl, text="删除选中", command=self._remove_selected))
        ctrl.add(ttk.Button(ctrl, text="立即刷新", command=self._refresh_now))
        ctrl.add(ttk.Label(ctrl, text="刷新间隔(秒):"), padx=(8, 2))
        self.interval_var = tk.StringVar(value=str(self.interval))
        ctrl.add(ttk.Spinbox(ctrl, from_=1, to=3600, textvariable=self.interval_var,
                             width=6, command=self._apply_interval))
        self.color_var = tk.BooleanVar(value=self.cn_color)
        ctrl.add(ttk.Checkbutton(ctrl, text="红涨绿跌", variable=self.color_var,
                                 command=self._toggle_color), padx=(8, 2))

        # 表格: 按市场分页面(全部 / A股 / ETF / 港股 / 美股 / 加密)
        cols = ("mkt", "code", "name", "concept", "price", "change", "pct", "pct_prev", "delta",
                "flowamt", "flowpct", "lhb", "open", "high", "low", "prev", "volume", "time")
        headers = ("市场", "代码", "名称", "概念/板块", "现价", "涨跌", "涨跌幅", "昨涨幅", "涨幅差",
                   "主力净额", "主力净占比", "龙虎榜", "开盘", "最高", "最低", "昨收", "成交量", "更新时间")
        widths = (48, 76, 108, 190, 82, 82, 82, 76, 76, 100, 92, 118, 78, 78, 78, 78, 90, 128)
        self.watch_cols = cols
        self.watch_headers = dict(zip(cols, headers))
        self.watch_table = ttk.Frame(self.tab_watch, padding=(8, 4))
        self.watch_table.pack(fill="both", expand=True)
        # 页面标签行(胶囊按钮): 全部 / A股 / ETF / 港股 / 美股 / 加密
        tabrow = ttk.Frame(self.watch_table)
        tabrow.pack(fill="x", pady=(0, 4))
        self.watch_page_tabs = {}
        self.watch_page_counts = {}
        for key, label in WATCH_PAGES:
            lbl = ttk.Label(tabrow, text=f"  {label}  ", style="PageTab.TLabel",
                            cursor="hand2")
            lbl.pack(side="left", padx=(0, 4))
            lbl.bind("<Button-1>", lambda e, k=key: self._select_watch_page(k, persist=True))
            self.watch_page_tabs[key] = lbl
        body = ttk.Frame(self.watch_table)
        body.pack(fill="both", expand=True)
        self.watch_trees = {}
        self.watch_tree_frames = {}
        for key, _label in WATCH_PAGES:
            tf = ttk.Frame(body)
            self.watch_tree_frames[key] = tf
            tree = ttk.Treeview(tf, columns=cols, show="headings")
            for c, h, w in zip(cols, headers, widths):
                tree.heading(c, text=h, command=lambda col=c, k=key: self._sort_watch(col, k))
                tree.column(c, width=w, anchor="e")
            for c in ("name", "code", "mkt", "concept"):
                tree.column(c, anchor="w")
            tree.column("time", anchor="center")
            vsb = ttk.Scrollbar(tf, orient="vertical", command=tree.yview)
            hsb = ttk.Scrollbar(tf, orient="horizontal", command=tree.xview)
            tree.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)
            tree.grid(row=0, column=0, sticky="nsew")
            vsb.grid(row=0, column=1, sticky="ns")
            hsb.grid(row=1, column=0, sticky="ew")
            tf.rowconfigure(0, weight=1)
            tf.columnconfigure(0, weight=1)
            tree.tag_configure("up", foreground=COLOR_UP_DEFAULT)
            tree.tag_configure("down", foreground=COLOR_DOWN_DEFAULT)
            tree.tag_configure("flat", foreground=COLOR_FLAT)
            tree.tag_configure("dragrow", background="#3A2F0B")
            tree.bind("<Double-1>", self._open_detail)
            tree.bind("<Button-3>", self._on_watch_right_click)
            # 拖动行调整本页市场范围内自选股的顺序(松手后写回配置)
            self._bind_tree_drag(
                tree,
                (lambda k=key: self._on_watch_drag_start(k)),
                (lambda order, iids, k=key: self._on_watch_drag_drop(k, order, iids)))
            self.watch_trees[key] = tree
        self._select_watch_page(self.watch_page or "all")

        self.status_var = tk.StringVar(value="加载中...")
        ttk.Label(self.tab_watch, textvariable=self.status_var, anchor="w",
                  padding=(8, 4)).pack(fill="x")


    def _start_worker(self):
        threading.Thread(target=self._worker, daemon=True).start()

    def _worker(self):
        last_err = 0.0
        while not self._stop:
            started = time.time()
            try:
                res = self._fetch_all()
                res["ts"] = time.strftime("%H:%M:%S")
                self._queue.put(res)
            except Exception as e:
                # 1 秒轮询下同一错误最多每分钟记一次, 避免刷爆日志
                if time.time() - last_err > 60:
                    _LOG.warning("自选行情抓取异常: %s", e)
                    last_err = time.time()
            # 固定节拍: 抓取耗时计入间隔, 1 秒档不会被网络耗时拖成 2 秒
            wait = max(0.2, self.interval - (time.time() - started))
            self._refresh_event.wait(timeout=wait)
            self._refresh_event.clear()

    def _fetch_all(self):
        with self._lock:
            syms = list(self.watchlist)

        items = []
        crypto_syms = []
        for sym in syms:
            c = classify_symbol(sym)
            if not c:
                continue
            if c[2] == "cr":
                crypto_syms.append(sym)
            else:
                items.append((sym, sina_code(sym), c[0]))
        for _name, tcode in INDEXES:
            items.append((tcode, sina_code(tcode), tcode))

        quotes, sources = fetch_quotes_auto(items)
        crypto_quotes = {}
        if crypto_syms:
            # 境外加密接口可能被墙/限频; 后台刷新, 主循环只读缓存
            if (time.time() - _CRYPTO_SNAP["ts"] >= _CRYPTO_SNAP_TTL
                    and not _CRYPTO_SNAP["busy"]):
                _CRYPTO_SNAP["busy"] = True

                def _bg_crypto(syms=tuple(crypto_syms)):
                    try:
                        q, _src = fetch_crypto_quotes(list(syms))
                        if q:
                            _CRYPTO_SNAP["map"] = q
                            _CRYPTO_SNAP["ts"] = time.time()
                    except Exception:
                        pass
                    finally:
                        _CRYPTO_SNAP["busy"] = False

                threading.Thread(target=_bg_crypto, daemon=True).start()
            crypto_quotes = _CRYPTO_SNAP["map"]
            quotes.update(crypto_quotes)

        # 主力资金(大单+超大单)批量快照: A股/港股/美股; 后台刷新, 主循环只读缓存
        flow_map = _FLOW_SNAP["map"]
        if (time.time() - _FLOW_SNAP["ts"] >= _FLOW_SNAP_TTL
                and time.time() >= _FLOW_SNAP.get("next", 0.0)
                and not _FLOW_SNAP["busy"]):
            canon = {}
            for sym in syms:
                c2 = classify_symbol(sym)
                if c2 and c2[2] != "cr":
                    canon[c2[0]] = sym
            _FLOW_SNAP["busy"] = True

            def _bg_flow(mapping=dict(canon)):
                try:
                    snap = factor_engine.fetch_flow_snapshot(list(mapping))
                    if snap:
                        _FLOW_SNAP["map"] = {mapping[k]: v for k, v in snap.items()
                                             if k in mapping}
                        _FLOW_SNAP["ts"] = time.time()
                        _FLOW_SNAP["next"] = time.time() + _FLOW_SNAP_TTL
                    else:
                        _FLOW_SNAP["next"] = time.time() + 60
                except Exception:
                    _FLOW_SNAP["next"] = time.time() + 60
                finally:
                    _FLOW_SNAP["busy"] = False

            threading.Thread(target=_bg_flow, daemon=True).start()

        # 龙虎榜机构席位(仅 A股): 盘中数据不变, 后台低频刷新
        lhb_map = _LHB_SNAP["map"]
        if (time.time() - _LHB_SNAP["ts"] >= _LHB_SNAP_TTL
                and time.time() >= _LHB_SNAP.get("next", 0.0)
                and not _LHB_SNAP["busy"]
                and any((classify_symbol(s) or ("", "", ""))[2] in ("sh", "sz", "bj")
                        for s in syms)):
            _LHB_SNAP["busy"] = True

            def _bg_lhb():
                try:
                    snap = factor_engine.lhb_snapshot(20)
                    if snap:
                        _LHB_SNAP["map"] = snap
                        _LHB_SNAP["ts"] = time.time()
                        _LHB_SNAP["next"] = time.time() + _LHB_SNAP_TTL
                    else:
                        _LHB_SNAP["next"] = time.time() + 300
                except Exception:
                    _LHB_SNAP["next"] = time.time() + 300
                finally:
                    _LHB_SNAP["busy"] = False

            threading.Thread(target=_bg_lhb, daemon=True).start()

        stocks = {}
        prev_items = []
        for sym in syms:
            c = classify_symbol(sym)
            if not c:
                continue
            data = quotes.get(sym)
            if not data:
                continue
            _tcode, _disp, mkt = c
            ksym = ("us" + data["qt_code"]) if (mkt == "us" and data.get("qt_code")) else c[0]
            fl = flow_map.get(sym) or {}
            data["flow_main"] = fl.get("main")
            data["flow_pct"] = fl.get("pct")
            if mkt in ("sh", "sz", "bj"):
                lh = lhb_map.get(c[0]) or {}
                data["lhb_net"] = lh.get("net")
                data["lhb_days"] = lh.get("days")
                data["lhb_known"] = bool(lhb_map)
            stocks[sym] = [data, mkt]
            prev_items.append((sym, ksym))

        def attach_prev(item):
            sym, ksym = item
            # 只读缓存: 冷启动时缺失就先用 "--", 后台线程补齐, 不拖慢 1 秒循环
            with _KLINE_LOCK:
                m = _KLINE_CACHE.get(ksym)
            if m is None:
                _warm_prev(ksym)
            return sym, m

        if prev_items:
            for sym, m in map(attach_prev, prev_items):
                data = stocks.get(sym)
                if data and m and m.get("p") is not None and data[0].get("pct") is not None:
                    data[0]["pct_prev"] = m["p"]
                    data[0]["delta"] = round(data[0]["pct"] - m["p"], 2)

        # 板块概念(A股/ETF, 磁盘缓存; 首次抓取后基本不再请求)
        def attach_conc(sym):
            items = fetch_concepts(sym)
            return sym, items

        conc_syms = []
        for sym in stocks:
            c = classify_symbol(sym)
            if c and c[2] in ("sh", "sz", "bj"):
                conc_syms.append(sym)
        if conc_syms:
            with ThreadPoolExecutor(max_workers=16) as ex:
                for sym, items in ex.map(attach_conc, conc_syms):
                    data = stocks.get(sym)
                    if data:
                        txt = concepts_text(items)
                        if txt == "—" and is_etf(sym):
                            txt = "ETF"
                        data[0]["concepts"] = items
                        data[0]["concepts_text"] = txt
        stocks = {k: tuple(v) for k, v in stocks.items()}

        indexes = {}
        for name, tcode in INDEXES:
            data = quotes.get(tcode)
            if data:
                indexes[name] = data
        return {"stocks": stocks, "indexes": indexes,
                "source": f"新浪批量 {sources['sina']} · 腾讯回退 {sources['tencent']}"
                          f" · Yahoo {sources.get('yahoo', 0)}"
                          f" · 东财 {sources.get('eastmoney', 0)}"
                          f" · 加密 {len(crypto_quotes)}"}

    def _poll(self):
        dirty = False
        try:
            while True:
                res = self._queue.get_nowait()
                stocks = res.get("stocks", {})
                # 新增自选还没被本轮主循环带回时, 用即时抓取结果顶住, 避免闪回「获取失败」
                if self._added_quotes:
                    with self._lock:
                        wl = set(self.watchlist)
                    stocks = dict(stocks)
                    for sym, ent in list(self._added_quotes.items()):
                        if sym not in wl:
                            self._added_quotes.pop(sym, None)
                        elif stocks.get(sym) and stocks[sym][0]:
                            self._added_quotes.pop(sym, None)
                        else:
                            stocks[sym] = ent
                self.stock_results = stocks
                self.index_results = res.get("indexes", {})
                self.last_update = res.get("ts", "")
                self.quote_source = res.get("source", self.quote_source)
                self._render_indexes()
                dirty = True
        except queue.Empty:
            pass
        # 新增自选立即抓取的行情: 先合并这一只, 下一轮全量刷新(1 秒内)接管
        try:
            while True:
                sym, q = self._add_queue.get_nowait()
                self._add_inflight.discard(sym)
                dirty = True
                if not q:
                    continue
                c = classify_symbol(sym)
                mkt = c[2] if c else ""
                old = self.stock_results.get(sym)
                d = dict(old[0]) if old and old[0] else {}
                d.update(q)
                ent = (d, mkt or (old[1] if old else ""))
                self.stock_results = dict(self.stock_results)
                self.stock_results[sym] = ent
                self._added_quotes[sym] = ent
        except queue.Empty:
            pass
        if dirty:
            self._render_table()
        self.root.after(300, self._poll)

    def _fetch_one_quote(self, sym):
        """解析单个代码并用与主刷新相同的源链抓取一次行情(新增自选时立即显示股价)。"""
        c = classify_symbol(sym)
        if not c:
            return None
        tcode, _disp, mkt = c
        try:
            if mkt == "cr":
                q, _src = fetch_crypto_quotes([sym])
                if q.get(sym):
                    # 同步进加密快照, 1 秒主循环无需等 TTL 就能带上这只
                    m = dict(_CRYPTO_SNAP.get("map") or {})
                    m[sym] = q[sym]
                    _CRYPTO_SNAP["map"] = m
                return q.get(sym)
            q, _src = fetch_quotes_auto([(sym, sina_code(sym), tcode)])
            return q.get(sym)
        except Exception as e:
            _LOG.debug("单只行情抓取失败 %s: %s", sym, e)
            return None

    def _prefetch_added(self, syms):
        """新增自选后立刻并发抓行情, 结果入队由 _poll 合并进表格。"""
        for sym in syms:
            with self._lock:
                if sym not in self.watchlist or sym in self._add_inflight:
                    continue
                self._add_inflight.add(sym)

            def work(s=sym):
                q = self._fetch_one_quote(s)
                self._add_queue.put((s, q))

            threading.Thread(target=work, daemon=True).start()

    def _render_indexes(self):
        up, down = self._up_color()
        for name, _tcode in INDEXES:
            d = self.index_results.get(name)
            v = self.index_vars[name]
            lbl = self.index_labels[name]
            if not d or d.get("price") is None:
                v.set("--")
                lbl.configure(foreground=COLOR_FLAT)
                continue
            chg = d.get("change") or 0
            color = COLOR_FLAT if chg == 0 else (up if chg > 0 else down)
            v.set(f"{fmt_price(d['price'])} {fmt_signed(d.get('change'))} {fmt_pct(d.get('pct'))}")
            lbl.configure(foreground=color)

    def _render_table(self):
        def lhb_cell(d):
            v = d.get("lhb_net")
            if v is None:
                return "未上榜" if d.get("lhb_known") else "--"
            txt = fmt_flow_amount(v)
            days = d.get("lhb_days")
            if days:
                txt += f" {days}天"
            return txt

        with self._lock:
            all_syms = list(self.watchlist)
        groups = {k: [] for k, _ in WATCH_PAGES}
        groups["all"] = all_syms
        for sym in all_syms:
            groups.setdefault(watch_market_key(sym), []).append(sym)

        values, tags = {}, {}
        for sym in all_syms:
            entry = self.stock_results.get(sym)
            c = classify_symbol(sym)
            mkt = c[2] if c else ""
            if not entry or entry[0] is None:
                pending = sym in self._add_inflight
                values[sym] = (
                    MARKET_LABEL.get(mkt, "?"), sym, "--", "--", "--", "--", "--",
                    "--", "--", "--", "--", "--", "--", "--", "--", "--", "--",
                    "加载中…" if pending else "获取失败")
                tags[sym] = "flat"
                continue
            d, _ = entry
            chg = d.get("change") or 0
            tag = "flat" if chg == 0 else ("up" if chg > 0 else "down")
            etf = is_etf(sym)
            if mkt == "cr":
                pf, sf = fmt_crypto_price, fmt_crypto_signed
            elif etf:
                pf = lambda v: "--" if v is None else f"{v:.3f}"
                sf = lambda v: "--" if v is None else f"{v:+.3f}"
            else:
                pf, sf = fmt_price, fmt_signed
            tags[sym] = tag
            values[sym] = (
                "ETF/LOF" if etf else MARKET_LABEL.get(mkt, "?"),
                sym,
                d.get("name") or "",
                d.get("concepts_text") or "—",
                pf(d.get("price")),
                sf(d.get("change")),
                fmt_pct(d.get("pct")),
                fmt_pct(d.get("pct_prev")),
                fmt_pct(d.get("delta")),
                fmt_flow_amount(d.get("flow_main")),
                fmt_pct(d.get("flow_pct")),
                lhb_cell(d),
                pf(d.get("open")),
                pf(d.get("high")),
                pf(d.get("low")),
                pf(d.get("prev_close")),
                fmt_vol(d.get("volume")),
                d.get("time") or "",
            )

        # 每个市场页各自原地更新: 1 秒刷新不整表重建, 保持滚动位置、选中行与拖动态
        for key, _label in WATCH_PAGES:
            self._render_watch_page(key, groups.get(key, []), values, tags)
        # 页面标签上的数量
        for key, label in WATCH_PAGES:
            n_k = len(groups.get(key, ()))
            if self.watch_page_counts.get(key) != n_k:
                self.watch_page_counts[key] = n_k
                lbl = self.watch_page_tabs.get(key)
                if lbl is not None:
                    lbl.configure(text=f"  {label} {n_k}  ")

        n = len(all_syms)
        ok = len(self.stock_results)
        src = self.quote_source or "新浪/腾讯自动"
        mix = " · ".join(f"{label} {len(groups.get(key, ()))}"
                         for key, label in WATCH_PAGES[1:])
        self.status_var.set(
            f"数据源: {src} (延时) · 最后刷新 {self.last_update} · 共 {n} 只 ({mix}) · 正常 {ok} · "
            f"双击行打开详情页 · 拖动行可调整顺序"
        )

    def _render_watch_page(self, key, syms, values, tags):
        """把某市场页的数据原地更新到对应的 Treeview。"""
        tree = self.watch_trees.get(key)
        if tree is None:
            return
        order = list(syms)
        st = self.watch_sort.get(key)
        if st:
            order = self._sorted_watch(order, st[0], st[1])
        cur = {}
        for iid in tree.get_children(""):
            row = tree.item(iid, "values")
            if row and len(row) > 1:
                cur[str(row[1])] = iid
        for sym, iid in list(cur.items()):
            if sym not in values:
                tree.delete(iid)
                cur.pop(sym, None)
        _wst = self._drag_states.get(tree)
        drag_iid = _wst.get("iid") if (_wst and _wst.get("moved")) else None
        dragging = bool(drag_iid)
        for sym in order:
            iid = cur.get(sym)
            if iid:
                t = (tags[sym], "dragrow") if (dragging and iid == drag_iid) else (tags[sym],)
                tree.item(iid, values=values[sym], tags=t)
            else:
                cur[sym] = tree.insert("", "end", values=values[sym], tags=(tags[sym],))
        desired = [cur[s] for s in order]
        if not dragging and list(tree.get_children("")) != desired:
            for idx, iid in enumerate(desired):
                tree.move(iid, "", idx)

    # ---------------- 自选股分市场页面 ----------------
    def _select_watch_page(self, key, persist=False):
        """切换自选盯盘的市场页面(全部 / A股 / ETF / 港股 / 美股 / 加密)。"""
        if key not in self.watch_trees:
            key = "all"
        changed = (key != self.watch_page)
        self.watch_page = key
        for k, lbl in getattr(self, "watch_page_tabs", {}).items():
            try:
                lbl.configure(style="PageTabOn.TLabel" if k == key else "PageTab.TLabel")
            except tk.TclError:
                pass
        for k, tf in getattr(self, "watch_tree_frames", {}).items():
            try:
                if k == key:
                    tf.pack(fill="both", expand=True)
                else:
                    tf.pack_forget()
            except tk.TclError:
                pass
        self.tree = self.watch_trees.get(key) or self.watch_trees["all"]
        if persist and changed:
            self._save_config()

    # ---------------- 自选股交互 ----------------
    def _add_symbols(self):
        raw = self.add_var.get()
        if not raw.strip():
            return
        added = []
        for part in raw.replace(",", " ").replace(";", " ").replace("，", " ").split():
            c = classify_symbol(part)
            if not c:
                continue
            _tcode, disp, _mkt = c
            with self._lock:
                if disp not in self.watchlist:
                    self.watchlist.append(disp)
                    added.append(disp)
        self.add_var.set("")
        if added:
            # 当前在某个市场页且新增股票不在本页时, 切到对应市场页(多市场则切到全部), 保证新行可见
            pages_added = {watch_market_key(s) for s in added}
            if (self.watch_page != "all" and not pages_added <= {self.watch_page}):
                self._select_watch_page(
                    next(iter(pages_added)) if len(pages_added) == 1 else "all")
            self._save_config()
            # 立即抓取新增标的的行情并先显示出来(不等下一轮全量刷新)
            self._prefetch_added(added)
            self._render_table()
            self._refresh_event.set()
        else:
            messagebox.showinfo("提示", "未添加新代码(可能已存在或格式不对)。\n"
                                "示例: AAPL / 600519 / 00700 / sh600519")

    def _remove_selected(self):
        tree = self.tree
        sel = tree.selection()
        if not sel:
            return
        for item in sel:
            code = tree.item(item, "values")[1]
            self._added_quotes.pop(code, None)
            self._add_inflight.discard(code)
            with self._lock:
                if code in self.watchlist:
                    self.watchlist.remove(code)
        self._save_config()
        self._render_table()
        self._refresh_event.set()

    def _refresh_now(self):
        self._refresh_event.set()

    def _apply_interval(self):
        try:
            self.interval = max(1, min(3600, int(self.interval_var.get())))
        except ValueError:
            self.interval = 1
        self.interval_var.set(str(self.interval))
        self._save_config()
        self._refresh_event.set()

    def _toggle_color(self):
        self.cn_color = self.color_var.get()
        self._save_config()
        self._render_indexes()
        self._render_table()

    def _open_detail(self, event=None):
        tree = getattr(event, "widget", None)
        if not isinstance(tree, ttk.Treeview):
            tree = self.tree
        sel = tree.selection()
        if not sel:
            return
        code = tree.item(sel[0], "values")[1]
        c = classify_symbol(code)
        if not c:
            return
        _tcode, disp, mkt = c
        webbrowser.open(detail_url(mkt, disp))

    # ================ 选股器 ================
    def _build_screen_tab(self):
        top = FlowFrame(self.tab_screen, padding=(8, 6))
        top.pack(fill="x")
        add = top.add

        _mkt_label = {"a": "A股全市场选股", "us": "美股全市场选股",
                      "etf": "ETF选股"}.get(getattr(self, "screen_market", "a"), "A股全市场选股")
        self.screen_title_var = tk.StringVar(value=_mkt_label)
        add(ttk.Label(top, textvariable=self.screen_title_var,
                      font=("Microsoft YaHei", 11, "bold")), padx=(0, 8))
        add(ttk.Label(top, text="市场"))
        self.screen_market_var = tk.StringVar(
            value={"a": "A股", "us": "美股", "etf": "ETF"}.get(
                getattr(self, "screen_market", "a"), "A股"))
        add(ttk.Combobox(top, textvariable=self.screen_market_var, width=6,
                         state="readonly", values=("A股", "美股", "ETF")))
        self.screen_market_var.trace_add("write", lambda *a: self._screen_market_changed())

        add(ttk.Label(top, text="涨幅"))
        self.f_min_var = tk.StringVar(value="4.0")
        add(ttk.Entry(top, textvariable=self.f_min_var, width=5))
        add(ttk.Label(top, text="% ~"))
        self.f_max_var = tk.StringVar(value="5.0")
        add(ttk.Entry(top, textvariable=self.f_max_var, width=5))
        add(ttk.Label(top, text="%"))

        self.f_x1_label = add(ttk.Label(top, text="量比≥"))
        self.f_lb_var = tk.StringVar(value="1.5")
        self.f_lb_entry = add(ttk.Entry(top, textvariable=self.f_lb_var, width=5))

        self.f_x2_label = add(ttk.Label(top, text="换手率≥"))
        self.f_hs_var = tk.StringVar(value="3.0")
        self.f_hs_entry = add(ttk.Entry(top, textvariable=self.f_hs_var, width=5))
        self.f_x2_suffix = add(ttk.Label(top, text="%"))

        add(ttk.Label(top, text="排序"))
        self.sort_var = tk.StringVar(value="量比")
        self.screen_sort_combo = add(ttk.Combobox(
            top, textvariable=self.sort_var, width=8, state="readonly",
            values=("量比", "换手率", "涨跌幅", "昨涨幅", "涨幅差", "连涨",
                    "24h消息", "买入信号", "成交额", "开盘倾向")))

        self.screen_btn = add(ttk.Button(top, text="查询", style="Accent.TButton",
                                         command=self._run_screen), padx=6)
        self.screen_wencai_btn = add(ttk.Button(top, text="转问财",
                                                command=self._screen_to_wencai))
        add(ttk.Button(top, text="导出CSV", command=self._export_screen_csv))
        self.screen_count_var = tk.StringVar(value="点击「查询」开始筛选")
        add(ttk.Label(top, textvariable=self.screen_count_var, foreground=FG_MUTED),
            padx=(10, 0))

        # 第二行: 当日 vs 昨日 对比条件(量化筛股)
        top2 = ttk.Frame(self.tab_screen, padding=(8, 0))
        top2.pack(fill="x")
        ttk.Label(top2, text="昨日涨幅").pack(side="left")
        self.f_prev_min_var = tk.StringVar(value="")      # 留空 = 不限
        ttk.Entry(top2, textvariable=self.f_prev_min_var, width=5).pack(side="left")
        ttk.Label(top2, text="% ~ ").pack(side="left")
        self.f_prev_max_var = tk.StringVar(value="")
        ttk.Entry(top2, textvariable=self.f_prev_max_var, width=5).pack(side="left")
        ttk.Label(top2, text="%").pack(side="left")
        ttk.Label(top2, text="  连涨≥").pack(side="left")
        self.f_streak_var = tk.StringVar(value="")
        ttk.Entry(top2, textvariable=self.f_streak_var, width=4).pack(side="left")
        ttk.Label(top2, text="天(含今日)").pack(side="left")
        self.f_accel_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(top2, text="仅看涨幅加速(今日>昨日)", variable=self.f_accel_var).pack(side="left", padx=10)
        self.f_news_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(top2, text="仅看24h有利好", variable=self.f_news_var).pack(side="left", padx=4)
        self.f_signal_var = tk.BooleanVar(value=False)
        ttk.Checkbutton(top2, text="仅看买入候选(≥3项共振)", variable=self.f_signal_var).pack(side="left", padx=4)
        ttk.Label(top2, text="· 留空/不勾 = 不限", foreground=FG_MUTED).pack(side="left", padx=6)

        # 结果表格
        cols = ("code", "name", "industry", "concept", "price", "pct", "pct_prev",
                "delta", "streak", "news", "lb", "hs", "amount", "volume", "bias", "signal")
        headers = ("代码", "名称", "行业", "概念/板块", "现价", "涨跌幅", "昨涨幅",
                   "涨幅差", "连涨", "24h消息", "量比", "换手率", "成交额", "成交量",
                   "开盘倾向", "买入信号")
        widths = (72, 100, 76, 170, 76, 76, 72, 72, 48, 96, 60, 72, 80, 84, 92, 84)
        self.screen_cols = cols
        self.screen_headers = dict(zip(cols, headers))
        tf = ttk.Frame(self.tab_screen, padding=(8, 4))
        tf.pack(fill="both", expand=True)
        self.stree = ttk.Treeview(tf, columns=cols, show="headings")
        for c, h, w in zip(cols, headers, widths):
            self.stree.heading(c, text=h, command=lambda col=c: self._sort_screen(col))
            self.stree.column(c, width=w, anchor="e")
        self.stree.column("name", anchor="w")
        self.stree.column("code", anchor="w")
        self.stree.column("industry", anchor="w")
        self.stree.column("concept", anchor="w")
        svsb = ttk.Scrollbar(tf, orient="vertical", command=self.stree.yview)
        shsb = ttk.Scrollbar(tf, orient="horizontal", command=self.stree.xview)
        self.stree.configure(yscrollcommand=svsb.set, xscrollcommand=shsb.set)
        self.stree.grid(row=0, column=0, sticky="nsew")
        svsb.grid(row=0, column=1, sticky="ns")
        shsb.grid(row=1, column=0, sticky="ew")
        tf.rowconfigure(0, weight=1)
        tf.columnconfigure(0, weight=1)
        self.stree.tag_configure("up", foreground=COLOR_UP_DEFAULT)
        self.stree.tag_configure("down", foreground=COLOR_DOWN_DEFAULT)
        self.stree.tag_configure("flat", foreground=COLOR_FLAT)
        # 买入候选行背景高亮(与涨跌前景色叠加: 多标签各管各的选项)
        self.stree.tag_configure("sig3", background="#3A2F0B", foreground=ACCENT_HOVER)   # 候选(3项共振)
        self.stree.tag_configure("sig4", background="#5E4E0C", foreground=ACCENT_HOVER)   # 强候选(4项)
        self.stree.bind("<Double-1>", self._open_screen_detail)
        self.stree.bind("<Button-3>", self._on_screen_right_click)

        # 分页栏
        pg = ttk.Frame(self.tab_screen, padding=(8, 4))
        pg.pack(fill="x")
        ttk.Button(pg, text="上一页", command=self._screen_prev).pack(side="left")
        self.page_var = tk.StringVar(value="第 1 / 1 页")
        ttk.Label(pg, textvariable=self.page_var, width=16).pack(side="left", padx=6)
        ttk.Button(pg, text="下一页", command=self._screen_next).pack(side="left")
        ttk.Label(pg, text="  每页").pack(side="left", padx=(16, 2))
        self.page_size_var = tk.StringVar(value="50")
        ttk.Combobox(pg, textvariable=self.page_size_var, width=5, state="readonly",
                     values=("20", "50", "100")).pack(side="left")
        self.page_size_var.trace_add("write", lambda *a: self._screen_page_size_changed())
        ttk.Label(pg, text="条   跳转:").pack(side="left", padx=4)
        self.goto_var = tk.StringVar()
        ttk.Entry(pg, textvariable=self.goto_var, width=5).pack(side="left")
        ttk.Button(pg, text="跳转", command=self._screen_goto).pack(side="left", padx=2)
        ttk.Label(pg, text="黄底=买入候选 · 条件(4项共振): 倾向≥60 / 涨幅加速 / 连涨≥2 / 24h无利空",
                  foreground=FG_MUTED).pack(side="left", padx=14)
        self._screen_market_changed()

    def _screen_market_changed(self):
        if not hasattr(self, "screen_market_var"):
            return
        m = {"A股": "a", "美股": "us", "ETF": "etf"}.get(
            self.screen_market_var.get(), "a")
        self.screen_market = m
        cfg = {
            "a": ("A股全市场选股", "   量比≥", "  换手率≥", "%", "1.5", "3.0"),
            "etf": ("ETF选股", "  成交额≥(亿)", "  换手率≥", "%", "1.0", "0.5"),
            "us": ("美股全市场选股", "  成交额≥(百万$)", "  市值≥(亿$)", "", "50", "100"),
        }[m]
        self.screen_title_var.set(cfg[0])
        self.f_x1_label.configure(text=cfg[1])
        self.f_x2_label.configure(text=cfg[2])
        self.f_x2_suffix.configure(text=cfg[3])
        self.f_lb_var.set(cfg[4])
        self.f_hs_var.set(cfg[5])
        self.screen_wencai_btn.configure(state="normal" if m == "a" else "disabled")
        vals = {
            "a": ("量比", "换手率", "涨跌幅", "昨涨幅", "涨幅差", "连涨",
                  "24h消息", "买入信号", "成交额", "开盘倾向"),
            "etf": ("成交额", "换手率", "涨跌幅", "昨涨幅", "涨幅差", "连涨",
                    "24h消息", "买入信号", "开盘倾向"),
            "us": ("涨跌幅", "成交额", "昨涨幅", "涨幅差", "连涨",
                   "24h消息", "买入信号", "开盘倾向"),
        }[m]
        self.screen_sort_combo.configure(values=vals)
        if self.sort_var.get() not in vals:
            self.sort_var.set(vals[0])
        self.screen_count_var.set("选择条件后点「查询」")

    def _run_screen(self):
        if self._screen_busy:
            return

        def opt_float(var):
            """可选数值过滤项: 留空返回 None(=不限)。"""
            s = (var.get() or "").strip()
            return float(s) if s else None
        try:
            f_min = float(self.f_min_var.get())
            f_max = float(self.f_max_var.get())
            x1 = float(self.f_lb_var.get())
            x2 = float(self.f_hs_var.get())
            p_min = opt_float(self.f_prev_min_var)
            p_max = opt_float(self.f_prev_max_var)
            st_min = opt_float(self.f_streak_var)
        except ValueError:
            messagebox.showwarning("参数错误", "请填写数字: 涨幅区间 / 筛选条件 / 昨日涨幅 / 连涨")
            return
        market = getattr(self, "screen_market", "a")
        if market == "a":
            lb_min, hs_min, amount_min, cap_min = x1, x2, 0, 0
        elif market == "etf":
            lb_min, hs_min, amount_min, cap_min = 0, x2, x1 * 1e8, 0
        else:
            lb_min, hs_min, amount_min, cap_min = 0, 0, x1 * 1e6, x2 * 1e8
        if f_min > f_max:
            f_min, f_max = f_max, f_min
        if p_min is not None and p_max is not None and p_min > p_max:
            p_min, p_max = p_max, p_min
        if st_min is not None:
            st_min = max(0, st_min)
        accel_only = self.f_accel_var.get()
        news_only = self.f_news_var.get()
        signal_only = self.f_signal_var.get()

        self._screen_busy = True
        self.screen_btn.configure(state="disabled")
        self.screen_count_var.set("筛选中, 请稍候...")

        sort_name = self.sort_var.get()

        def work():
            try:
                label = {"a": "A股", "us": "美股", "etf": "ETF"}.get(market, market)
                self._screen_queue.put(("status", f"正在抓取 {label} 行情..."))
                raw = fetch_screen_universe(market, f_min)
                # 第一段: 涨幅区间 + 市场对应的成交额/市值/换手率
                cands = []
                for r in raw:
                    cp = to_float(r.get("pct"))
                    if cp is None or not (f_min <= cp <= f_max):
                        continue
                    if amount_min and (r.get("amount") or 0) < amount_min:
                        continue
                    if cap_min and (r.get("market_cap") or 0) < cap_min:
                        continue
                    hs = to_float(r.get("turnover")) or 0.0
                    if hs_min and hs < hs_min:
                        continue
                    cands.append(r)
                # 第二段: A股/ETF 补齐量比/换手(带 TTL 缓存)
                if market in ("a", "etf") and cands:
                    self._screen_queue.put(("status",
                                            f"正在批量补齐量比... ({len(cands)} 只)"))
                    em_items = [(r.get("symbol"), em_quote_candidates(r.get("symbol")))
                                for r in cands]
                    em_quotes = fetch_em_quotes(em_items)
                    for r in cands:
                        q = em_quotes.get(r.get("symbol"))
                        if q:
                            if q.get("volume_ratio") is not None:
                                r["lb"] = q["volume_ratio"]
                            if q.get("turnover") is not None:
                                r["hs"] = q["turnover"]

                    def enrich(r):
                        if r.get("lb") is not None and r.get("hs") is not None:
                            return r
                        lb, hs = fetch_a_metrics(r.get("symbol"))
                        if lb is not None:
                            r["lb"] = lb
                        if hs is not None:
                            r["hs"] = hs
                        return r
                    missing = [r for r in cands
                               if r.get("lb") is None or r.get("hs") is None]
                    if missing:
                        with ThreadPoolExecutor(max_workers=24) as ex:
                            list(ex.map(enrich, missing))
                else:
                    for r in cands:
                        if r.get("lb") is None:
                            r["lb"] = 0.0
                        if r.get("hs") is None:
                            r["hs"] = to_float(r.get("turnover")) or 0.0
                # 第三段: 日K补齐「昨日」指标(昨涨幅/连涨/昨日量比, 当日缓存), 供对比过滤与打分
                self._screen_queue.put(("status",
                                        f"正在抓取日K对比昨涨幅... ({len(cands)} 只)"))

                def enrich_kline(r):
                    m = fetch_prev_metrics(r.get("symbol"))
                    if m:
                        r["pct_prev"] = m.get("p")
                        r["streak_base"] = m.get("s")
                        r["vr"] = m.get("vr")
                    return r
                if cands:
                    with ThreadPoolExecutor(max_workers=24) as ex:
                        cands = list(ex.map(enrich_kline, cands))
                # 第四段: 24h消息面(东财个股资讯, 利好/利空计数), 参与过滤与打分
                self._screen_queue.put(("status",
                                        f"正在抓取24h消息面... ({len(cands)} 只)"))

                def enrich_news(r):
                    sym = r.get("symbol") or ""
                    _items, stats = fetch_stock_news(sym[:2], sym[2:])
                    r["news_pos"] = stats.get("n_pos", 0)
                    r["news_neg"] = stats.get("n_neg", 0)
                    return r
                if cands:
                    with ThreadPoolExecutor(max_workers=24) as ex:
                        cands = list(ex.map(enrich_news, cands))
                # 组装行(含全部原始因子字段) + 当日 vs 昨日对比过滤, 暂不填开盘倾向
                rows = []
                for r in cands:
                    lb = to_float(r.get("lb")) or 0.0
                    if lb < lb_min:
                        continue
                    cp = to_float(r.get("pct"))
                    pp = r.get("pct_prev")
                    # 昨日涨幅区间过滤(启用该条件时, 数据缺失的直接排除)
                    if p_min is not None and (pp is None or pp < p_min):
                        continue
                    if p_max is not None and (pp is None or pp > p_max):
                        continue
                    delta = round(cp - pp, 2) if (cp is not None and pp is not None) else None
                    if accel_only and (delta is None or delta <= 0):
                        continue
                    streak = None
                    if r.get("streak_base") is not None:
                        streak = r["streak_base"] + 1 if (cp is not None and cp > 0) else 0
                    if st_min is not None and (streak is None or streak < st_min):
                        continue
                    n_pos = r.get("news_pos") or 0
                    n_neg = r.get("news_neg") or 0
                    if news_only and n_pos < 1:
                        continue
                    rows.append({
                        "code": r.get("code"), "name": r.get("name"),
                        "symbol": r.get("symbol"),
                        "price": to_float(r.get("price")),
                        "pct": cp,
                        "pct_prev": pp,
                        "delta": delta,
                        "streak": streak,
                        "vr": r.get("vr"),
                        "news_pos": n_pos,
                        "news_neg": n_neg,
                        "news_score": n_pos - n_neg,
                        "lb": lb,
                        "hs": to_float(r.get("hs")) or to_float(r.get("turnover")) or 0.0,
                        "amount": to_float(r.get("amount"), 0),
                        "volume": to_float(r.get("volume"), 0),
                        "high": to_float(r.get("high")),
                        "low": to_float(r.get("low")),
                        "industry": r.get("industry") or "…",
                        "market": r.get("market") or market,
                    })
                # 横截面多因子合成开盘倾向(分位排名 + 加权, 0~100)
                open_bias_composite(rows)
                # 买入候选信号: 4项多头条件共振计数, >=3 项黄底高亮
                for r in rows:
                    r["signal"] = buy_signal(r)
                if signal_only:
                    rows = [r for r in rows if r["signal"] >= SIGNAL_CAND]
                sort_key = {"量比": "lb", "换手率": "hs", "涨跌幅": "pct", "昨涨幅": "pct_prev",
                            "涨幅差": "delta", "连涨": "streak", "24h消息": "news_score",
                            "买入信号": "signal", "成交额": "amount", "开盘倾向": "bias"}
                key = sort_key.get(sort_name, "lb")
                rows.sort(key=lambda x: x.get(key) if x.get(key) is not None else -1e18, reverse=True)
                # 先显示(行业占位为 …)
                self._screen_queue.put(("deliver", rows, False))
                # 第三段: 补齐行业(带缓存), 完成后更新
                if rows:
                    def add_industry(row):
                        if (row.get("market") in ("us", "etf")
                                or row.get("industry") not in ("", "…", None)):
                            if not row.get("industry"):
                                row["industry"] = "—"
                            return row
                        row["industry"] = fetch_industry(row.get("symbol"))
                        return row
                    with ThreadPoolExecutor(max_workers=16) as ex:
                        rows = list(ex.map(add_industry, rows))

                    def add_concepts(row):
                        c = classify_symbol(row.get("symbol"))
                        if c and c[2] in ("sh", "sz", "bj"):
                            txt = concepts_text(fetch_concepts(row.get("symbol")))
                            if txt == "—":
                                txt = row.get("industry") or "—"
                            row["concepts_text"] = txt
                        else:
                            row["concepts_text"] = row.get("industry") or "—"
                        return row
                    with ThreadPoolExecutor(max_workers=16) as ex:
                        rows = list(ex.map(add_concepts, rows))
                    _save_concept_cache()
                self._screen_queue.put(("deliver", rows, True))
            except Exception as e:
                err = str(e)
                _LOG.exception("选股器查询失败")
                self._screen_queue.put(("deliver", [], True))
                self._screen_queue.put(("status", f"查询失败: {err}"))

        threading.Thread(target=work, daemon=True).start()

    def _screen_pump(self):
        try:
            while True:
                item = self._screen_queue.get_nowait()
                if item[0] == "status":
                    self.screen_count_var.set(item[1])
                elif item[0] == "deliver":
                    self._deliver(item[1], item[2])
        except queue.Empty:
            pass
        try:
            self.root.after(200, self._screen_pump)
        except Exception:
            pass

    def _deliver(self, rows, final):
        self.screen_rows = rows
        if self.screen_sort_col:
            self._apply_screen_sort()
        self.screen_page = 0
        self._render_screen_table()
        if final:
            self._screen_busy = False
            self.screen_btn.configure(state="normal")
            n_sig = sum(1 for r in rows if (r.get("signal") or 0) >= SIGNAL_CAND)
            n_strong = sum(1 for r in rows if (r.get("signal") or 0) >= SIGNAL_STRONG)
            self.screen_count_var.set(
                f"共筛出 {len(rows)} 只 · 买入候选 {n_sig} 只(黄底, 其中强候选 {n_strong})")
            _save_industry_cache()
            _save_kline_cache()
        else:
            self.screen_count_var.set(f"已筛出 {len(rows)} 只, 正在补齐行业...")

    def _total_pages(self):
        if not self.screen_rows:
            return 1
        return max(1, (len(self.screen_rows) + self.screen_page_size - 1) // self.screen_page_size)

    def _render_screen_table(self):
        self.stree.delete(*self.stree.get_children())
        pages = self._total_pages()
        self.screen_page = max(0, min(self.screen_page, pages - 1))
        start = self.screen_page * self.screen_page_size
        chunk = self.screen_rows[start:start + self.screen_page_size]
        for r in chunk:
            label = r.get("bias_label") or "中性"
            bias_tag = "up" if label == "高开" else ("down" if label == "低开" else "flat")
            sig = r.get("signal") or 0
            # 信号>=3 加黄底标签(背景), 与涨跌前景色标签叠加
            tags = ((f"sig{sig}",) if sig >= SIGNAL_CAND else ()) + (bias_tag,)
            score = r.get("bias")
            bias_text = "--" if score is None else f"{label} {score:d}"
            vals = (
                r["code"],
                r["name"] or "",
                r.get("industry") or "—",
                r.get("concepts_text") or "—",
                fmt_price(r.get("price")),
                fmt_pct(r.get("pct")),
                fmt_pct(r.get("pct_prev")),
                fmt_pct(r.get("delta")),
                "--" if r.get("streak") is None else f"{r['streak']}",
                fmt_news(r),
                fmt_price(r.get("lb")),
                fmt_pct_plain(r.get("hs")),
                fmt_amount(r.get("amount")),
                fmt_vol(r.get("volume")),
                bias_text,
                "★" * sig,
            )
            self.stree.insert("", "end", values=vals, tags=tags)
        self.page_var.set(f"第 {self.screen_page + 1} / {pages} 页")

    def _export_screen_csv(self):
        rows = getattr(self, "screen_rows", [])
        if not rows:
            messagebox.showinfo("导出", "当前没有筛选结果，请先查询", parent=self.root)
            return
        headers = ["代码", "名称", "行业", "概念/板块", "现价", "涨跌幅%",
                   "昨涨幅%", "涨幅差", "连涨", "24h利好", "24h利空", "量比",
                   "换手率%", "成交额", "成交量", "开盘倾向", "倾向标签", "买入信号"]
        data = [[
            r.get("code"), r.get("name"), r.get("industry"),
            r.get("concepts_text"),
            r.get("price"), r.get("pct"), r.get("pct_prev"), r.get("delta"),
            r.get("streak"), r.get("news_pos"), r.get("news_neg"),
            r.get("lb"), r.get("hs"), r.get("amount"), r.get("volume"),
            r.get("bias"), r.get("bias_label"), r.get("signal"),
        ] for r in rows]
        mkt = {"a": "A股", "us": "美股", "etf": "ETF"}.get(
            getattr(self, "screen_market", "a"), "a")
        path = export_rows_csv(
            self.root, "导出选股结果",
            f"screen_{mkt}_{time.strftime('%Y%m%d_%H%M')}.csv", headers, data)
        if path:
            self.screen_count_var.set(f"已导出 {len(data)} 行 → {path}")

    def _screen_sort_value(self, r, col):
        """选股器行某列的可排序值; None 表示缺失(排最后)。"""
        if col == "news":
            return r.get("news_score")
        if col in ("price", "pct", "pct_prev", "delta", "streak", "lb", "hs", "amount",
                   "volume", "bias", "signal"):
            return r.get(col)
        return r.get(col) or ""

    def _apply_screen_sort(self):
        col = self.screen_sort_col
        if not col or not self.screen_rows:
            return
        keyed = [(self._screen_sort_value(r, col), r) for r in self.screen_rows]
        present = [(v, r) for v, r in keyed if v is not None]
        missing = [r for v, r in keyed if v is None]
        present.sort(key=lambda t: t[0], reverse=self.screen_sort_desc)
        self.screen_rows = [r for _v, r in present] + missing

    def _update_screen_headings(self):
        for c in self.screen_cols:
            base = self.screen_headers[c]
            if c == self.screen_sort_col:
                self.stree.heading(c, text=base + (" ▼" if self.screen_sort_desc else " ▲"))
            else:
                self.stree.heading(c, text=base)

    def _sort_screen(self, col):
        if self.screen_sort_col == col:
            self.screen_sort_desc = not self.screen_sort_desc
        else:
            self.screen_sort_col = col
            self.screen_sort_desc = False
        self._apply_screen_sort()
        self.screen_page = 0
        self._update_screen_headings()
        self._render_screen_table()

    def _screen_prev(self):
        if self.screen_page > 0:
            self.screen_page -= 1
            self._render_screen_table()

    def _screen_next(self):
        if self.screen_page < self._total_pages() - 1:
            self.screen_page += 1
            self._render_screen_table()

    def _screen_goto(self):
        try:
            p = int(self.goto_var.get())
        except ValueError:
            return
        pages = self._total_pages()
        self.screen_page = max(0, min(p - 1, pages - 1))
        self.goto_var.set("")
        self._render_screen_table()

    def _screen_page_size_changed(self):
        try:
            self.screen_page_size = int(self.page_size_var.get())
        except ValueError:
            self.screen_page_size = 50
        self.screen_page = 0
        self._render_screen_table()

    def _open_screen_detail(self, _event):
        sel = self.stree.selection()
        if not sel:
            return
        code = self.stree.item(sel[0], "values")[0]
        sym = ""
        for r in self.screen_rows:
            if r["code"] == code:
                sym = r.get("symbol", "")
                break
        webbrowser.open(f"https://gu.qq.com/{sym}" if sym else f"https://gu.qq.com/{code}")

    # ---------------- 排序(自选盯盘表头, 每个市场页各自记录) ----------------
    def _sort_watch(self, col, page=None):
        page = page or self.watch_page
        cur = self.watch_sort.get(page)
        if cur and cur[0] == col:
            self.watch_sort[page] = (col, not cur[1])
        else:
            self.watch_sort[page] = (col, False)
        self._update_watch_headings(page)
        self._render_table()

    def _watch_sort_value(self, sym, col):
        """返回该列可排序值; None 表示缺失(固定排最后)。"""
        entry = self.stock_results.get(sym)
        if not entry or entry[0] is None:
            return None
        d = entry[0]
        if col == "flowamt":
            return d.get("flow_main")
        if col == "flowpct":
            return d.get("flow_pct")
        if col == "lhb":
            return d.get("lhb_net")
        if col in WATCH_NUMERIC_COLS:
            return d.get(col)
        if col == "code":
            return sym
        if col == "name":
            return d.get("name") or None
        if col == "mkt":
            c = classify_symbol(sym)
            return c[2] if c else None
        if col == "time":
            return d.get("time") or None
        return None

    def _sorted_watch(self, syms, col=None, desc=None):
        if col is None:
            st = self.watch_sort.get(self.watch_page)
            if not st:
                return list(syms)
            col, desc = st
        vals = {s: self._watch_sort_value(s, col) for s in syms}
        present = [(s, vals[s]) for s in syms if vals[s] is not None]
        missing = [s for s in syms if vals[s] is None]
        present.sort(key=lambda t: t[1], reverse=desc)
        return [s for s, _v in present] + missing

    def _update_watch_headings(self, page=None):
        keys = [page] if page else list(getattr(self, "watch_trees", {}))
        for k in keys:
            tree = self.watch_trees.get(k)
            if tree is None:
                continue
            st = self.watch_sort.get(k)
            col, desc = st if st else (None, False)
            for c in self.watch_cols:
                base = self.watch_headers[c]
                if c == col:
                    tree.heading(c, text=base + (" ▼" if desc else " ▲"))
                else:
                    tree.heading(c, text=base)

    # ---------------- 表格行拖动排序(自选盯盘 / 因子筛选结果) ----------------
    def _bind_tree_drag(self, tree, on_start, on_drop, key_idx=1):
        """让 Treeview 支持按住行上下拖动重排。
        on_start(): 拖动真正开始(超过阈值)时回调, 可在此取消列排序等;
        on_drop(order, iids): 松手时回调, order 为表格当前从上到下的 key 列表(第 key_idx 列),
        iids 为当前从上到下的行 iid 列表。
        多选、双击、表头点击/分隔线拖动、右键菜单均不受影响。
        """
        self._drag_states[tree] = {"tree": tree, "iid": None, "moved": False, "y0": 0,
                                   "job": None, "key_idx": key_idx,
                                   "on_start": on_start, "on_drop": on_drop}
        tree.bind("<ButtonPress-1>", self._drag_press, add="+")
        tree.bind("<B1-Motion>", self._drag_motion, add="+")
        tree.bind("<ButtonRelease-1>", self._drag_release, add="+")

    def _drag_state(self, widget):
        try:
            return self._drag_states.get(widget)
        except (TypeError, AttributeError):
            return None

    def _drag_cancel_job(self, st):
        job = st.get("job")
        if job is not None:
            st["job"] = None
            try:
                self.root.after_cancel(job)
            except Exception:
                pass

    def _drag_press(self, event):
        st = self._drag_state(event.widget)
        if st is None:
            return None
        self._drag_cancel_job(st)
        st["iid"] = None
        st["moved"] = False
        tree = st["tree"]
        try:
            region = tree.identify_region(event.x, event.y)
        except tk.TclError:
            return None
        if region not in ("cell", "tree"):
            return None
        iid = tree.identify_row(event.y)
        if iid:
            st["iid"] = iid
            st["y0"] = event.y
        return None

    def _drag_motion(self, event):
        st = self._drag_state(event.widget)
        if st is None:
            return None
        tree = st["tree"]
        iid = st.get("iid")
        if not iid:
            return None
        if not tree.exists(iid):
            st["iid"] = None
            return None
        if not st["moved"]:
            if abs(event.y - st.get("y0", 0)) < 5:
                return None
            st["moved"] = True
            if st.get("on_start"):
                try:
                    st["on_start"]()
                except Exception as e:
                    _LOG.warning("拖动开始回调异常: %s", e)
            try:
                tree.configure(cursor="fleur")
                tree.selection_set(iid)
                tags = tuple(tree.item(iid, "tags") or ())
                if "dragrow" not in tags:
                    tree.item(iid, tags=tags + ("dragrow",))
            except tk.TclError:
                pass
        self._drag_place(st, event.y)
        h = tree.winfo_height()
        if event.y < 24 or event.y > h - 24:
            if st.get("job") is None:
                st["job"] = self.root.after(70, lambda: self._drag_scroll_tick(st))
        return "break"

    def _drag_place(self, st, y):
        tree = st["tree"]
        iid = st["iid"]
        if not iid or not tree.exists(iid):
            return
        tgt = tree.identify_row(y)
        if tgt == iid:
            return
        if tgt:
            try:
                tree.move(iid, "", tree.index(tgt))
                tree.selection_set(iid)
            except tk.TclError:
                pass
            return
        # 指针在行间或空白处: 移到最近的可见行
        best = None
        for c in tree.get_children(""):
            bb = tree.bbox(c)
            if not bb:
                continue
            d = abs(bb[1] + bb[3] / 2.0 - y)
            if best is None or d < best[0]:
                best = (d, c)
        if best and best[1] != iid:
            try:
                tree.move(iid, "", tree.index(best[1]))
                tree.selection_set(iid)
            except tk.TclError:
                pass

    def _drag_scroll_tick(self, st):
        st["job"] = None
        tree = st.get("tree")
        iid = st.get("iid")
        if tree is None or not iid or not st.get("moved"):
            return
        try:
            y = tree.winfo_pointery() - tree.winfo_rooty()
            h = tree.winfo_height()
        except tk.TclError:
            return
        if y < 24:
            tree.yview_scroll(-1, "units")
        elif y > h - 24:
            tree.yview_scroll(1, "units")
        else:
            return
        self._drag_place(st, max(1, min(h - 1, y)))
        st["job"] = self.root.after(70, lambda: self._drag_scroll_tick(st))

    def _drag_release(self, event):
        st = self._drag_state(event.widget)
        if st is None:
            return None
        iid = st.get("iid")
        moved = st.get("moved")
        st["iid"] = None
        st["moved"] = False
        self._drag_cancel_job(st)
        if not moved or not iid:
            return None
        tree = st["tree"]
        try:
            tree.configure(cursor="")
            if tree.exists(iid):
                tree.item(iid, tags=tuple(t for t in (tree.item(iid, "tags") or ())
                                          if t != "dragrow"))
        except tk.TclError:
            pass
        iids = list(tree.get_children(""))
        order = []
        for r in iids:
            vals = tree.item(r, "values")
            if vals and len(vals) > st["key_idx"]:
                order.append(str(vals[st["key_idx"]]))
        if st.get("on_drop"):
            try:
                st["on_drop"](order, iids)
            except Exception as e:
                _LOG.warning("拖动排序回调异常: %s", e)
        return "break"

    def _apply_watch_order(self, page, order):
        """把某市场页的显示顺序合并回完整自选列表: 只重排该市场股票占用的槽位, 其它市场位置不变。"""
        if not order:
            return False
        with self._lock:
            wl = list(self.watchlist)
            if page == "all":
                known = set(order)
                new = [s for s in order if s in wl] + [s for s in wl if s not in known]
            else:
                slots = [i for i, s in enumerate(wl) if watch_market_key(s) == page]
                if not slots:
                    return False
                members = {wl[i] for i in slots}
                seq = [s for s in order if s in members]
                used = set(seq)
                seq += [wl[i] for i in slots if wl[i] not in used]
                new = list(wl)
                for i, s in zip(slots, seq):
                    new[i] = s
            if new != wl:
                self.watchlist = new
                return True
        return False

    def _on_watch_drag_start(self, page="all"):
        # 拖动会退出该页表头排序: 先把当前显示顺序定为该市场股票在自选列表中的顺序
        tree = self.watch_trees.get(page)
        if tree is None:
            return
        order = []
        for r in tree.get_children(""):
            vals = tree.item(r, "values")
            if vals and len(vals) > 1:
                order.append(str(vals[1]))
        changed = self._apply_watch_order(page, order)
        if self.watch_sort.pop(page, None) is not None:
            self._update_watch_headings(page)
        if changed:
            # 排序视图被定为手工顺序时立即持久化, 即使随后没有移动到新位置
            self._save_config()

    def _on_watch_drag_drop(self, page, order, _iids=None):
        changed = self._apply_watch_order(page, order)
        if changed:
            self._save_config()
        self._render_table()

    def _on_factor_drag_start(self):
        if self.factor_sort_col:
            self.factor_sort_col = None
            self._update_factor_result_headings()

    def _on_factor_drag_drop(self, _order, iids=None):
        if not self.factor_rows or not iids:
            return
        shown = []
        for k in iids:
            k = str(k)
            if k.startswith("f") and k[1:].isdigit():
                i = int(k[1:])
                if 0 <= i < len(self.factor_rows) and i not in shown:
                    shown.append(i)
        if not shown:
            return
        seen = set(shown)
        self.factor_rows = [self.factor_rows[i] for i in shown] + \
                           [r for i, r in enumerate(self.factor_rows) if i not in seen]
        self.factor_sort_col = None
        self._update_factor_result_headings()
        self._render_factor_results()

    # ---------------- 右键菜单: 复制代码 / 公告消息 ----------------
    def _copy_code(self, code):
        self.root.clipboard_clear()
        self.root.clipboard_append(code)
        self.root.update()

    def _show_context_menu(self, event, code):
        menu = tk.Menu(self.root, tearoff=0, bg=BG_CARD, fg=FG_TEXT,
                       activebackground=BG_HOVER, activeforeground=ACCENT,
                       bd=0, relief="flat")
        menu.add_command(label=f"复制代码 {code}", command=lambda: self._copy_code(code))
        menu.add_command(label="查看板块概念", command=lambda: self._open_concepts(code))
        menu.add_command(label="查看分笔成交", command=lambda: self._open_ticks(code))
        menu.add_command(label="综合评分/买入区间", command=lambda: self._open_evaluation(code))
        c = classify_symbol(code)
        mkt = c[2] if c else ""
        if mkt == "cr":
            menu.add_command(label="打开 Binance 行情",
                             command=lambda: webbrowser.open(detail_url("cr", c[1])))
        else:
            menu.add_command(label="查看24h资讯", command=lambda: self._open_news24(code))
            if mkt in ("sh", "sz", "bj"):
                menu.add_command(label="查看公告消息", command=lambda: self._open_news(code))
        self._popup = menu
        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            menu.grab_release()

    def _on_watch_right_click(self, event):
        tree = event.widget if isinstance(event.widget, ttk.Treeview) else self.tree
        row = tree.identify_row(event.y)
        if not row:
            return
        tree.selection_set(row)
        code = tree.item(row, "values")[1]
        self._show_context_menu(event, code)

    def _on_screen_right_click(self, event):
        row = self.stree.identify_row(event.y)
        if not row:
            return
        self.stree.selection_set(row)
        code = self.stree.item(row, "values")[0]
        self._show_context_menu(event, code)

    # ---------------- 综合评估弹窗 ----------------
    def _open_concepts(self, code):
        c = classify_symbol(code)
        if not c:
            messagebox.showinfo("板块概念", "无法识别该代码", parent=self.root)
            return
        _tcode, disp, mkt = c
        win = tk.Toplevel(self.root)
        win.configure(bg=BG_ROOT)
        win.title(f"板块概念 - {disp}")
        win.geometry("560x480")
        hdr = ttk.Frame(win, padding=(10, 8))
        hdr.pack(fill="x")
        ttk.Label(hdr, text=f"{disp} 所属板块",
                  font=("Microsoft YaHei", 11, "bold")).pack(side="left")
        status = tk.StringVar(value="加载中...")
        ttk.Label(hdr, textvariable=status, foreground=FG_MUTED).pack(side="right")

        tf = ttk.Frame(win, padding=(10, 2))
        tf.pack(fill="both", expand=True)
        cols = ("name", "code", "pct")
        headers = ("板块/概念", "板块代码", "今日涨跌幅")
        widths = (260, 100, 100)
        tree = ttk.Treeview(tf, columns=cols, show="headings")
        for col, h, w in zip(cols, headers, widths):
            tree.heading(col, text=h)
            tree.column(col, width=w, anchor="e" if col == "pct" else "w")
        vsb = ttk.Scrollbar(tf, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=vsb.set)
        tree.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        tree.tag_configure("up", foreground=COLOR_UP_DEFAULT)
        tree.tag_configure("down", foreground=COLOR_DOWN_DEFAULT)
        tree.tag_configure("flat", foreground=COLOR_FLAT)
        ttk.Label(win, text="双击板块打开东方财富板块行情 · 概念为关键词归类，不构成投资建议",
                  foreground=FG_MUTED, padding=(10, 4)).pack(fill="x")

        items = fetch_concepts(code)
        if not items:
            status.set("暂无板块数据" if mkt in ("sh", "sz", "bj")
                       else "仅支持 A股/ETF，海外股票见综合评估行业")
        else:
            status.set(f"共 {len(items)} 个板块 · 东方财富")
            for it in items:
                pct = it.get("pct")
                tag = "flat" if not pct else ("up" if pct > 0 else "down")
                tree.insert("", "end", values=(it.get("name"), it.get("code"),
                                               fmt_pct(pct)), tags=(tag,))

        def open_board(_e):
            sel = tree.selection()
            if not sel:
                return
            vals = tree.item(sel[0], "values")
            if len(vals) >= 2 and str(vals[1]).startswith("BK"):
                webbrowser.open(f"https://quote.eastmoney.com/bk/90.{vals[1]}.html")
        tree.bind("<Double-1>", open_board)

    def _open_evaluation(self, code):
        c = classify_symbol(code)
        if not c:
            return
        quote = None
        entry = self.stock_results.get(code)
        if entry:
            quote = entry[0]
        factor_row = None
        for r in self.factor_rows:
            if r.get("symbol") == c[0] or (r.get("code") == c[1]
                                           and r.get("market") in (None, self.factor_market)):
                factor_row = r
                break

        win = tk.Toplevel(self.root)
        win.configure(bg=BG_ROOT)
        win.title(f"综合评估 - {c[1]}")
        win.geometry("780x700")
        win.transient(self.root)

        hdr = ttk.Frame(win, padding=(8, 6))
        hdr.pack(fill="x")
        ttk.Label(hdr, text=f"{c[1]} 综合评估",
                  font=("Microsoft YaHei", 11, "bold")).pack(side="left")
        status_var = tk.StringVar(value="分析中...")
        ttk.Label(hdr, textvariable=status_var, foreground=FG_MUTED).pack(side="right")

        tf = ttk.Frame(win, padding=(8, 4))
        tf.pack(fill="both", expand=True)
        text = tk.Text(tf, wrap="word", font=("Microsoft YaHei", 9),
                       background=BG_PANEL, foreground=FG_TEXT, insertbackground=FG_TEXT,
                       relief="flat", padx=10, pady=8, selectbackground=ACCENT,
                       selectforeground=BG_ROOT)
        vsb = ttk.Scrollbar(tf, orient="vertical", command=text.yview)
        text.configure(yscrollcommand=vsb.set)
        text.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        text.tag_configure("h", font=("Microsoft YaHei", 11, "bold"), spacing1=10, spacing3=4)
        text.tag_configure("buy", foreground=COLOR_UP_DEFAULT)
        text.tag_configure("sell", foreground=COLOR_DOWN_DEFAULT)
        text.tag_configure("warn", foreground=ACCENT)
        text.tag_configure("muted", foreground=FG_MUTED)
        text.configure(state="disabled")

        btns = ttk.Frame(win, padding=(8, 4))
        btns.pack(fill="x")
        refresh_btn = ttk.Button(btns, text="重新评估")
        refresh_btn.pack(side="left")
        copy_btn = ttk.Button(btns, text="复制报告",
                              command=lambda: self._copy_text(text.get("1.0", "end").strip()))
        copy_btn.pack(side="left", padx=6)
        ttk.Label(btns, text="研究参考，不构成投资建议", foreground=FG_MUTED).pack(side="right")

        q = queue.Queue()
        state = {"closed": False, "busy": False, "pump": None}

        def render(ev, lines):
            if state["closed"]:
                return
            text.configure(state="normal")
            text.delete("1.0", "end")
            for tag, line in lines:
                text.insert("end", line + "\n", tag)
            text.configure(state="disabled")
            if ev.get("error"):
                status_var.set(ev["error"])
            else:
                status_var.set(f"评分 {ev['score']}/100 · {ev['label']} · "
                               f"{time.strftime('%H:%M:%S')}")
            state["busy"] = False
            refresh_btn.configure(state="normal")

        def pump():
            if state["closed"]:
                return
            try:
                while True:
                    ev, lines = q.get_nowait()
                    render(ev, lines)
            except queue.Empty:
                pass
            state["pump"] = win.after(200, pump)

        def run():
            if state["busy"]:
                return
            state["busy"] = True
            refresh_btn.configure(state="disabled")
            status_var.set("分析中...")

            def work():
                try:
                    ev = collect_evaluation(code, quote=quote, factor_row=factor_row)
                    q.put((ev, format_evaluation(ev)))
                except Exception as e:
                    q.put(({"error": f"评估失败: {e}"}, [("warn", f"评估失败: {e}")]))

            threading.Thread(target=work, daemon=True).start()

        def close():
            state["closed"] = True
            aid = state.get("pump")
            if aid:
                try:
                    win.after_cancel(aid)
                except Exception:
                    pass
            win.destroy()

        refresh_btn.configure(command=run)
        win.protocol("WM_DELETE_WINDOW", close)
        pump()
        run()

    def _copy_text(self, value):
        self.root.clipboard_clear()
        self.root.clipboard_append(value)
        self.root.update()

    # ---------------- 分笔成交弹窗 ----------------
    def _open_ticks(self, code):
        c = classify_symbol(code)
        if not c:
            return
        _tcode, disp, _mkt = c
        pf = fmt_crypto_price if _mkt == "cr" else fmt_price
        win = tk.Toplevel(self.root)
        win.configure(bg=BG_ROOT)
        win.title(f"分笔/分时 - {disp}")
        win.geometry("620x560")
        win.transient(self.root)

        hdr = ttk.Frame(win, padding=(8, 6))
        hdr.pack(fill="x")
        ttk.Label(hdr, text=f"{disp} 分笔/分时 · 自动刷新 5 秒",
                  font=("Microsoft YaHei", 10, "bold")).pack(side="left")
        source_var = tk.StringVar(value="加载中...")
        ttk.Label(hdr, textvariable=source_var, foreground=FG_MUTED).pack(side="right")

        cols = ("time", "price", "volume", "direction")
        headers = ("时间", "价格", "量", "方向")
        widths = (120, 100, 100, 70)
        tf = ttk.Frame(win, padding=(8, 4))
        tf.pack(fill="both", expand=True)
        tree = ttk.Treeview(tf, columns=cols, show="headings")
        for col, h, w in zip(cols, headers, widths):
            tree.heading(col, text=h)
            tree.column(col, width=w, anchor="e")
        tree.column("time", anchor="w")
        vsb = ttk.Scrollbar(tf, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=vsb.set)
        tree.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        tree.tag_configure("buy", foreground=COLOR_UP_DEFAULT)
        tree.tag_configure("sell", foreground=COLOR_DOWN_DEFAULT)
        tree.tag_configure("flat", foreground=COLOR_FLAT)
        ttk.Label(win, text="量为数据源原始单位（A股通常为手）；仅作行情参考，不构成投资建议",
                  foreground=FG_MUTED).pack(anchor="w", padx=10, pady=(0, 6))

        state = {"closed": False, "after": None, "pump": None}
        tick_q = queue.Queue()

        def render(rows, src):
            if state["closed"]:
                return
            if rows:
                tree.delete(*tree.get_children())
                for r in rows[-300:]:
                    d = r.get("direction") or "中性"
                    tag = "buy" if d == "买" else ("sell" if d == "卖" else "flat")
                    tree.insert("", "end", values=(
                        r.get("time") or "", pf(r.get("price")),
                        fmt_vol(r.get("volume")), d), tags=(tag,))
                source_var.set(f"数据源: {src or '—'} · {len(rows)} 笔 · "
                               f"刷新 {time.strftime('%H:%M:%S')}")
            else:
                source_var.set(f"暂无数据/重试中 · {time.strftime('%H:%M:%S')}")

        def pump():
            if state["closed"]:
                return
            try:
                while True:
                    rows, src = tick_q.get_nowait()
                    render(rows, src)
            except queue.Empty:
                pass
            state["pump"] = win.after(200, pump)

        def refresh():
            if state["closed"]:
                return

            def work():
                rows, src = fetch_ticks(code, 50)
                tick_q.put((rows, src))

            threading.Thread(target=work, daemon=True).start()
            state["after"] = win.after(5000, refresh)

        def close():
            state["closed"] = True
            for key in ("after", "pump"):
                aid = state.get(key)
                if aid:
                    try:
                        win.after_cancel(aid)
                    except Exception:
                        pass
            win.destroy()

        win.protocol("WM_DELETE_WINDOW", close)
        pump()
        refresh()

    # ---------------- 公告消息弹窗 ----------------
    def _open_news(self, code):
        c = classify_symbol(code)
        mkt = c[2] if c else ""
        if mkt not in ("sh", "sz", "bj"):
            messagebox.showinfo("提示", "公告消息当前仅支持 A股。\n"
                                "(数据源为东方财富, 港股/美股无对应公告)")
            return
        disp = c[1]

        win = tk.Toplevel(self.root)
        win.configure(bg=BG_ROOT)
        win.title(f"公告消息 - {disp}")
        win.geometry("760x540")
        win.transient(self.root)

        hdr = ttk.Frame(win, padding=(8, 6))
        hdr.pack(fill="x")
        ttk.Label(hdr, text=f"{disp} 基本面公告 · 利好/利空为关键词启发式标注",
                  font=("Microsoft YaHei", 10, "bold")).pack(side="left")
        status = tk.StringVar(value="加载中...")
        ttk.Label(hdr, textvariable=status, foreground=FG_MUTED).pack(side="right")

        tf = ttk.Frame(win, padding=(8, 4))
        tf.pack(fill="both", expand=True)
        cols = ("date", "impact", "title", "art")
        headers = {"date": "日期", "impact": "影响", "title": "公告标题"}
        tree = ttk.Treeview(tf, columns=cols, show="headings")
        for c in ("date", "impact", "title"):
            tree.heading(c, text=headers[c], command=lambda col=c: sort(col))
        tree.column("date", width=90, anchor="center")
        tree.column("impact", width=56, anchor="center")
        tree.column("title", width=580, anchor="w")
        tree.column("art", width=0, stretch=False)
        vsb = ttk.Scrollbar(tf, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=vsb.set)
        tree.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        tree.tag_configure("利好", foreground=COLOR_UP_DEFAULT)
        tree.tag_configure("利空", foreground=COLOR_DOWN_DEFAULT)
        tree.tag_configure("中性", foreground=COLOR_FLAT)
        tree.bind("<Double-1>", lambda e: self._open_announce_detail(tree, disp))

        holder = {"rows": []}
        sort_state = {"col": None, "desc": False}
        impact_order = {"利好": 0, "中性": 1, "利空": 2}

        def sort_value(r, col):
            if col == "date":
                return r["date"]
            if col == "impact":
                return impact_order.get(r["impact"], 1)
            return r["title"]

        def render():
            tree.delete(*tree.get_children())
            for r in holder["rows"]:
                tree.insert("", "end",
                            values=(r["date"], r["impact"], r["title"], r["art_code"]),
                            tags=(r["impact"],))

        def sort(col):
            if sort_state["col"] == col:
                sort_state["desc"] = not sort_state["desc"]
            else:
                sort_state["col"] = col
                sort_state["desc"] = False
            holder["rows"].sort(key=lambda r: sort_value(r, sort_state["col"]),
                                reverse=sort_state["desc"])
            render()
            for c in ("date", "impact", "title"):
                mark = ""
                if sort_state["col"] == c:
                    mark = " ▼" if sort_state["desc"] else " ▲"
                tree.heading(c, text=headers[c] + mark)

        def work():
            try:
                rows = fetch_announcements(disp)
                err = None
            except Exception as ex:
                rows, err = [], str(ex)

            def update_ui():
                if err:
                    status.set(f"加载失败: {err}")
                    return
                holder["rows"] = rows
                render()
                n_pos = sum(1 for r in rows if r["impact"] == "利好")
                n_neg = sum(1 for r in rows if r["impact"] == "利空")
                status.set(f"共 {len(rows)} 条 · 利好 {n_pos} · 利空 {n_neg} · 双击查看详情")
            win.after(0, update_ui)

        threading.Thread(target=work, daemon=True).start()

    def _open_announce_detail(self, tree, code):
        sel = tree.selection()
        if not sel:
            return
        art = tree.item(sel[0], "values")[3]
        if art:
            url = art if str(art).startswith("http") else ANNOUNCE_DETAIL.format(code=code, art_code=art)
            webbrowser.open(url)

    # ---------------- 24h消息面弹窗(三市场) ----------------
    def _open_news24(self, code):
        """24h消息面弹窗: 东财个股资讯, 仅展示近24小时, 利好/利空关键词标注。"""
        c = classify_symbol(code)
        if not c:
            return
        _tcode, disp, mkt = c
        qt_code = ""
        entry = self.stock_results.get(code)     # 自选盯盘行情里有美股完整代码(如 AAPL.OQ)
        if entry and entry[0]:
            qt_code = entry[0].get("qt_code") or ""

        win = tk.Toplevel(self.root)
        win.configure(bg=BG_ROOT)
        win.title(f"24h消息面 - {disp}")
        win.geometry("880x560")
        win.transient(self.root)

        hdr = ttk.Frame(win, padding=(8, 6))
        hdr.pack(fill="x")
        ttk.Label(hdr, text=f"{disp} 近24小时资讯 · 利好/利空为关键词启发式标注",
                  font=("Microsoft YaHei", 10, "bold")).pack(side="left")
        status = tk.StringVar(value="加载中...")
        ttk.Label(hdr, textvariable=status, foreground=FG_MUTED).pack(side="right")

        tf = ttk.Frame(win, padding=(8, 4))
        tf.pack(fill="both", expand=True)
        cols = ("time", "impact", "title", "url")
        headers = {"time": "时间", "impact": "影响", "title": "标题"}
        tree = ttk.Treeview(tf, columns=cols, show="headings")
        for cname in ("time", "impact", "title"):
            tree.heading(cname, text=headers[cname])
        tree.column("time", width=96, anchor="center")
        tree.column("impact", width=56, anchor="center")
        tree.column("title", width=660, anchor="w")
        tree.column("url", width=0, stretch=False)
        vsb = ttk.Scrollbar(tf, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=vsb.set)
        tree.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        tree.tag_configure("利好", foreground=COLOR_UP_DEFAULT)
        tree.tag_configure("利空", foreground=COLOR_DOWN_DEFAULT)
        tree.tag_configure("中性", foreground=COLOR_FLAT)
        tree.bind("<Double-1>", lambda e: self._open_url_from_tree(tree, 3))

        def work():
            try:
                items, stats = fetch_stock_news(mkt, disp, qt_code, size=50)
                err = None
            except Exception as ex:
                items, stats, err = [], {"n_pos": 0, "n_neg": 0}, str(ex)

            def update_ui():
                if err:
                    status.set(f"加载失败: {err}")
                    return
                for it in items:
                    tree.insert("", "end", values=(it["time"], it["impact"], it["title"], it["url"]),
                                tags=(it["impact"],))
                if items:
                    status.set(f"共 {len(items)} 条 · 利好 {stats['n_pos']} · "
                               f"利空 {stats['n_neg']} · 双击打开原文")
                else:
                    status.set("近24小时无资讯")
            win.after(0, update_ui)

        threading.Thread(target=work, daemon=True).start()

    def _open_url_from_tree(self, tree, idx):
        sel = tree.selection()
        if not sel:
            return
        url = tree.item(sel[0], "values")[idx]
        if url:
            webbrowser.open(url)

    # ================ 综合评估 ================
    def _build_eval_tab(self):
        top = FlowFrame(self.tab_eval, padding=(8, 6))
        top.pack(fill="x")
        add = top.add
        add(ttk.Label(top, text="综合评估", font=("Microsoft YaHei", 11, "bold")))
        add(ttk.Label(top, text="代码"))
        self.eval_code_var = tk.StringVar(value=self._eval_last_code or "600519")
        ent = ttk.Entry(top, textvariable=self.eval_code_var, width=14)
        add(ent, padx=2)
        ent.bind("<Return>", lambda e: self._run_eval_tab())
        self.eval_btn = add(ttk.Button(top, text="评估", command=self._run_eval_tab,
                                       style="Accent.TButton"), padx=6)
        add(ttk.Button(top, text="复制报告", command=self._copy_eval_report))
        for code in ("AAPL", "600519", "510300", "BTC"):
            add(ttk.Button(top, text=code, width=7,
                           command=lambda c=code: self._eval_example(c)), padx=1)
        self.eval_status_var = tk.StringVar(
            value="支持 美股 / A股 / 港股 / ETF / 加密货币；输入代码后回车或点评估")
        ttk.Label(self.tab_eval, textvariable=self.eval_status_var,
                  foreground=FG_MUTED, padding=(8, 2)).pack(fill="x")

        tf = ttk.Frame(self.tab_eval, padding=(8, 4))
        tf.pack(fill="both", expand=True)
        self.eval_text = tk.Text(tf, wrap="word", font=("Microsoft YaHei", 9),
                                 background=BG_PANEL, foreground=FG_TEXT, insertbackground=FG_TEXT,
                                 relief="flat", padx=12, pady=10,
                                 selectbackground=ACCENT, selectforeground=BG_ROOT)
        vsb = ttk.Scrollbar(tf, orient="vertical", command=self.eval_text.yview)
        self.eval_text.configure(yscrollcommand=vsb.set)
        self.eval_text.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        self.eval_text.tag_configure("h", font=("Microsoft YaHei", 11, "bold"),
                                     spacing1=12, spacing3=4)
        self.eval_text.tag_configure("buy", foreground=COLOR_UP_DEFAULT)
        self.eval_text.tag_configure("sell", foreground=COLOR_DOWN_DEFAULT)
        self.eval_text.tag_configure("warn", foreground=ACCENT)
        self.eval_text.tag_configure("muted", foreground=FG_MUTED)
        self.eval_text.configure(state="disabled")
        if self._eval_last_lines:
            self._render_eval_tab_lines(self._eval_last_lines)

    def _eval_example(self, code):
        self.eval_code_var.set(code)
        self._run_eval_tab()

    def _run_eval_tab(self):
        if self._eval_busy:
            return
        code = self.eval_code_var.get().strip()
        c = classify_symbol(code)
        if not c:
            messagebox.showinfo("提示", "无法识别该代码，示例：AAPL / 600519 / 510300 / BTC / cr:PEPE")
            return
        quote = self.stock_results.get(code) or self.stock_results.get(c[1])
        quote = quote[0] if quote else None
        factor_row = None
        for r in self.factor_rows:
            if r.get("symbol") == c[0] or r.get("code") == c[1]:
                factor_row = r
                break
        self._eval_busy = True
        self.eval_btn.configure(state="disabled")
        self.eval_status_var.set(f"正在评估 {code} ...")

        def work():
            try:
                ev = collect_evaluation(code, quote=quote, factor_row=factor_row)
                self._eval_queue.put(("ok", ev, format_evaluation(ev)))
            except Exception as e:
                self._eval_queue.put(("err", str(e), None))

        threading.Thread(target=work, daemon=True).start()

    def _eval_pump(self):
        try:
            while True:
                kind, ev, lines = self._eval_queue.get_nowait()
                if kind == "ok":
                    self._eval_last_code = ev.get("code") or self.eval_code_var.get()
                    self._eval_last_report = "\n".join(line for _tag, line in lines)
                    self._eval_last_lines = lines
                    self._render_eval_tab_lines(lines)
                    self.eval_status_var.set(
                        f"{ev.get('name')} · 评分 {ev.get('score')}/100 · {ev.get('label')} · "
                        f"{time.strftime('%H:%M:%S')}")
                else:
                    self.eval_status_var.set(f"评估失败: {ev}")
                self._eval_busy = False
                self.eval_btn.configure(state="normal")
        except queue.Empty:
            pass
        try:
            self.root.after(250, self._eval_pump)
        except Exception:
            pass

    def _render_eval_tab_lines(self, lines):
        self.eval_text.configure(state="normal")
        self.eval_text.delete("1.0", "end")
        for tag, line in lines:
            self.eval_text.insert("end", line + "\n", tag)
        self.eval_text.configure(state="disabled")

    def _copy_eval_report(self):
        if not self._eval_last_report:
            return
        self._copy_text(self._eval_last_report)

    # ================ 因子选股 ================
    def _build_factor_tab(self):
        top = FlowFrame(self.tab_factor, padding=(8, 6))
        top.pack(fill="x")
        add = top.add

        add(ttk.Label(top, text="因子选股",
                      font=("Microsoft YaHei", 11, "bold")), padx=(0, 8))
        add(ttk.Label(top, text="市场"))
        self.factor_market_var = tk.StringVar(
            value={"a": "个股", "etf": "ETF", "crypto": "加密货币",
                   "us": "美股", "all": "个股+ETF"}.get(
                getattr(self, "factor_market", "all"), "个股+ETF"))
        add(ttk.Combobox(top, textvariable=self.factor_market_var, width=8,
                         state="readonly",
                         values=("个股+ETF", "个股", "ETF", "美股", "加密货币")))
        self.factor_market_var.trace_add("write", lambda *a: self._factor_market_changed())
        add(ttk.Label(top, text="池(成交额前)"))
        self.factor_limit_var = tk.StringVar(value=str(self.factor_limit))
        add(ttk.Combobox(top, textvariable=self.factor_limit_var, width=6,
                         state="readonly", values=("150", "300", "500")))
        add(ttk.Label(top, text="回看"))
        self.factor_lookback_var = tk.StringVar(value=str(self.factor_lookback))
        add(ttk.Combobox(top, textvariable=self.factor_lookback_var, width=6,
                         state="readonly", values=("120", "250")))
        add(ttk.Label(top, text="预测"))
        self.factor_horizon_var = tk.StringVar(value=str(self.factor_horizon))
        add(ttk.Combobox(top, textvariable=self.factor_horizon_var, width=4,
                         state="readonly", values=("1", "5")))
        add(ttk.Label(top, text="日"))
        self.factor_exclude_st_var = tk.BooleanVar(value=self.factor_exclude_st)
        self.factor_st_chk = add(ttk.Checkbutton(top, text="排除ST",
                                                 variable=self.factor_exclude_st_var))
        self.factor_exclude_limit_var = tk.BooleanVar(value=self.factor_exclude_limit)
        self.factor_limit_chk = add(ttk.Checkbutton(top, text="排除涨停",
                                                    variable=self.factor_exclude_limit_var))
        self.factor_neutralize_var = tk.BooleanVar(
            value=getattr(self, "factor_neutralize", False))
        add(ttk.Checkbutton(top, text="行业/规模中性",
                            variable=self.factor_neutralize_var))
        self.factor_buy_only_var = tk.BooleanVar(value=False)
        add(ttk.Checkbutton(top, text="仅看买入候选",
                            variable=self.factor_buy_only_var))
        add(ttk.Label(top, text="MA"))
        self.factor_ma_var = tk.StringVar(value=getattr(self, "factor_ma", "全部"))
        add(ttk.Combobox(top, textvariable=self.factor_ma_var, width=10,
                         state="readonly",
                         values=("全部", "站上MA5", "跌破MA5", "站上MA10", "跌破MA10",
                                 "站上MA20", "跌破MA20", "站上MA60", "跌破MA60")))
        self.factor_ma_var.trace_add("write", lambda *a: self._factor_ma_changed())
        add(ttk.Label(top, text="量/前2日"))
        self.factor_vol_var = tk.StringVar(value=getattr(self, "factor_vol", "全部"))
        add(ttk.Combobox(top, textvariable=self.factor_vol_var, width=12,
                         state="readonly",
                         values=("全部", "≈1倍(0.8~1.2)", "0.5~1.5倍",
                                 "放量≥1.5倍", "放量≥2倍", "放量≥3倍",
                                 "缩量≤0.8倍")))
        self.factor_vol_var.trace_add("write", lambda *a: self._factor_vol_changed())
        add(ttk.Label(top, text="得分≥"))
        self.factor_threshold_var = tk.StringVar(value=f"{self.factor_threshold:g}")
        add(ttk.Entry(top, textvariable=self.factor_threshold_var, width=5))
        self.factor_run_btn = add(ttk.Button(top, text="运行", style="Accent.TButton",
                                             command=self._run_factor), padx=6)
        self.factor_cancel_btn = add(ttk.Button(top, text="取消",
                                                command=self._factor_cancel_cmd,
                                                state="disabled"))
        add(ttk.Button(top, text="评价选中", command=self._eval_selected_factor))
        add(ttk.Button(top, text="量能回测", command=self._show_volume_analysis))
        add(ttk.Button(top, text="逻辑质检", command=self._show_factor_logic))
        add(ttk.Button(top, text="LLM提示词", command=self._export_llm_prompt))
        add(ttk.Button(top, text="导出CSV", command=self._export_factor_csv))

        info = ttk.Frame(self.tab_factor, padding=(8, 0))
        info.pack(fill="x")
        self.factor_status_var = tk.StringVar(
            value="点击「运行」: 抓取成交额前 N 只日K, 计算 RankIC/ICIR 并做样本外检验")
        ttk.Label(info, textvariable=self.factor_status_var, foreground=FG_MUTED).pack(side="left")
        ttk.Label(info, text="次日建议为研究候选 · 样本外证据不足时自动降级 · 不构成投资建议",
                  foreground=FG_MUTED).pack(side="right")

        paned = ttk.Panedwindow(self.tab_factor, orient="vertical")
        paned.pack(fill="both", expand=True, padx=8, pady=(4, 6))

        sf = ttk.LabelFrame(paned, text="因子有效性 (RankIC / ICIR / 样本外)", padding=(4, 2))
        fcols = ("name", "category", "mean_ic", "icir", "t", "coverage",
                 "recent_ic", "win_rate", "direction", "logic", "weight", "status")
        fheaders = ("因子", "类别", "平均IC", "ICIR", "t值", "覆盖率",
                    "近20日IC", "IC胜率", "方向", "逻辑", "权重", "状态")
        fwidths = (150, 62, 66, 58, 52, 58, 68, 60, 50, 58, 58, 170)
        self.factor_stat_cols = fcols
        self.factor_stat_headers = dict(zip(fcols, fheaders))
        self.fstats_tree = ttk.Treeview(sf, columns=fcols, show="headings", height=8)
        for c, h, w in zip(fcols, fheaders, fwidths):
            self.fstats_tree.heading(c, text=h, command=lambda col=c: self._sort_factor_stats(col))
            self.fstats_tree.column(c, width=w, anchor="e")
        for c in ("name", "category", "logic", "status"):
            self.fstats_tree.column(c, anchor="w")
        fsb = ttk.Scrollbar(sf, orient="vertical", command=self.fstats_tree.yview)
        self.fstats_tree.configure(yscrollcommand=fsb.set)
        self.fstats_tree.pack(side="left", fill="both", expand=True)
        fsb.pack(side="right", fill="y")
        self.fstats_tree.tag_configure("sel", background="#123A2A")
        self.fstats_tree.tag_configure("off", foreground=FG_MUTED)
        paned.add(sf, weight=1)

        rf = ttk.LabelFrame(paned, text="筛选结果 (按因子得分排序)", padding=(4, 2))
        rf_top = ttk.Frame(rf)
        rf_top.pack(fill="x")
        ttk.Label(rf_top, text="显示前").pack(side="left")
        self.factor_show_var = tk.StringVar(value=str(self.factor_show_n))
        ttk.Combobox(rf_top, textvariable=self.factor_show_var, width=5, state="readonly",
                     values=("20", "50", "100")).pack(side="left", padx=2)
        ttk.Label(rf_top, text="只 · 点击表头排序 · 双击打开详情 · 右键复制/资讯/公告",
                  foreground=FG_MUTED).pack(side="left", padx=6)
        self.factor_show_var.trace_add("write", lambda *a: self._render_factor_results())
        self.factor_buy_only_var.trace_add("write", lambda *a: self._render_factor_results())

        rcols = ("rank", "code", "name", "price", "pct", "pe", "pb", "score", "ma", "vol2",
                 "advice", "evidence", "flow1", "flow5", "flow20", "sup5", "lhb",
                 "mom", "trend", "vol", "liq", "flow", "value", "pattern", "market",
                 "ind", "top", "industry", "concept", "asof")
        rheaders = ("排名", "代码", "名称", "现价", "涨跌幅", "PE", "PB", "因子得分", "均线", "量/前2日",
                    "次日建议", "模型证据", "主力1日", "主力5日", "主力20日", "超大单5日",
                    "龙虎榜20日", "动量", "趋势", "波动", "流动性", "资金流", "估值", "形态",
                    "市场", "指标", "主要贡献", "行业", "概念/板块", "数据日")
        rwidths = (44, 66, 96, 70, 68, 58, 58, 62, 92, 76, 84, 62, 66, 66, 70, 76, 116,
                   50, 50, 50, 54, 56, 50, 50, 50, 50, 190, 78, 190, 78)
        self.factor_cols = rcols
        self.factor_headers = dict(zip(rcols, rheaders))
        rbox = ttk.Frame(rf)
        rbox.pack(fill="both", expand=True)
        self.factor_tree = ttk.Treeview(rbox, columns=rcols, show="headings")
        for c, h, w in zip(rcols, rheaders, rwidths):
            self.factor_tree.heading(c, text=h, command=lambda col=c: self._sort_factor_results(col))
            self.factor_tree.column(c, width=w, anchor="e")
        for c in ("code", "name", "top", "industry", "concept"):
            self.factor_tree.column(c, anchor="w")
        rysb = ttk.Scrollbar(rbox, orient="vertical", command=self.factor_tree.yview)
        rxsb = ttk.Scrollbar(rbox, orient="horizontal", command=self.factor_tree.xview)
        self.factor_tree.configure(yscrollcommand=rysb.set, xscrollcommand=rxsb.set)
        self.factor_tree.grid(row=0, column=0, sticky="nsew")
        rysb.grid(row=0, column=1, sticky="ns")
        rxsb.grid(row=1, column=0, sticky="ew")
        rbox.rowconfigure(0, weight=1)
        rbox.columnconfigure(0, weight=1)
        self.factor_tree.tag_configure("up", foreground=COLOR_UP_DEFAULT)
        self.factor_tree.tag_configure("down", foreground=COLOR_DOWN_DEFAULT)
        self.factor_tree.tag_configure("flat", foreground=COLOR_FLAT)
        self.factor_tree.tag_configure("hot", background="#123A2A")
        self.factor_tree.tag_configure("adv_strong", background="#5E4E0C")
        self.factor_tree.tag_configure("adv_buy", background="#3A2F0B")
        self.factor_tree.tag_configure("adv_caution", background="#132A3E")
        self.factor_tree.tag_configure("adv_avoid", background="#2B1C1E")
        self.factor_tree.bind("<Double-1>", self._open_factor_detail)
        self.factor_tree.bind("<Button-3>", self._on_factor_right_click)
        self.factor_tree.tag_configure("dragrow", background=BG_HOVER)
        # 拖动行手动调整因子结果顺序(本次结果内有效, 重新排序/重新运行后恢复)
        self._bind_tree_drag(self.factor_tree, self._on_factor_drag_start,
                             self._on_factor_drag_drop)
        paned.add(rf, weight=3)
        self._factor_market_changed()

    def _sync_factor_settings(self):
        if not hasattr(self, "factor_limit_var"):
            return

        def iv(var, default):
            try:
                return int(var.get())
            except (TypeError, ValueError):
                return default

        def fv(var, default):
            try:
                return float(var.get())
            except (TypeError, ValueError):
                return default

        self.factor_limit = max(50, min(800, iv(self.factor_limit_var, self.factor_limit)))
        self.factor_lookback = max(80, min(300, iv(self.factor_lookback_var, self.factor_lookback)))
        self.factor_horizon = 5 if iv(self.factor_horizon_var, self.factor_horizon) == 5 else 1
        self.factor_threshold = max(0.0, min(100.0, fv(self.factor_threshold_var,
                                                       self.factor_threshold)))
        self.factor_exclude_st = bool(self.factor_exclude_st_var.get())
        self.factor_exclude_limit = bool(self.factor_exclude_limit_var.get())
        self.factor_neutralize = bool(self.factor_neutralize_var.get())
        _ma = self.factor_ma_var.get() or "全部"
        _ma = {"上20": "站上MA20", "下20": "跌破MA20"}.get(_ma, _ma)
        _valid = ("全部", "站上MA5", "跌破MA5", "站上MA10", "跌破MA10",
                  "站上MA20", "跌破MA20", "站上MA60", "跌破MA60")
        self.factor_ma = _ma if _ma in _valid else "全部"
        _vol = self.factor_vol_var.get() or "全部"
        _vvalid = ("全部", "≈1倍(0.8~1.2)", "0.5~1.5倍",
                   "放量≥1.5倍", "放量≥2倍", "放量≥3倍", "缩量≤0.8倍")
        self.factor_vol = _vol if _vol in _vvalid else "全部"
        self.factor_market = {"个股+ETF": "all", "个股": "a", "ETF": "etf",
                              "美股": "us", "加密货币": "crypto"}.get(
            self.factor_market_var.get(), "all")
        self.factor_show_n = max(20, min(100, iv(self.factor_show_var, self.factor_show_n)))

    def _factor_ma_changed(self):
        _ma = self.factor_ma_var.get() or "全部"
        _ma = {"上20": "站上MA20", "下20": "跌破MA20"}.get(_ma, _ma)
        _valid = ("全部", "站上MA5", "跌破MA5", "站上MA10", "跌破MA10",
                  "站上MA20", "跌破MA20", "站上MA60", "跌破MA60")
        self.factor_ma = _ma if _ma in _valid else "全部"
        if self.factor_rows:
            self._render_factor_results()

    def _factor_vol_changed(self):
        self.factor_vol = self.factor_vol_var.get() or "全部"
        if self.factor_rows:
            self._render_factor_results()

    def _factor_market_changed(self):
        if not hasattr(self, "factor_market_var"):
            return
        m = {"个股+ETF": "all", "个股": "a", "ETF": "etf",
             "美股": "us", "加密货币": "crypto"}.get(
            self.factor_market_var.get(), "all")
        self.factor_market = m
        if hasattr(self, "factor_st_chk"):
            self.factor_st_chk.configure(state="normal" if m in ("a", "all") else "disabled")
        if hasattr(self, "factor_limit_chk"):
            self.factor_limit_chk.configure(
                state="normal" if m in ("a", "etf", "all") else "disabled")

    def _run_factor(self):
        if self._factor_busy:
            return
        if factor_engine is None:
            messagebox.showerror("因子引擎不可用",
                                 "未找到 factor_engine.py, 请确认它与 stock_monitor.py 同目录")
            return
        self._sync_factor_settings()
        limit = self.factor_limit
        lookback = self.factor_lookback
        horizon = self.factor_horizon
        exclude_st = self.factor_exclude_st
        exclude_limit = self.factor_exclude_limit
        neutralize = getattr(self, "factor_neutralize", False)
        market = self.factor_market
        threshold = self.factor_threshold
        self._factor_busy = True
        self._factor_cancel.clear()
        self.factor_run_btn.configure(state="disabled")
        self.factor_cancel_btn.configure(state="normal")
        self.factor_status_var.set("准备运行...")

        def progress(_stage, _done, _total, msg):
            self._factor_queue.put(("progress", msg))

        def work():
            try:
                result = factor_engine.run_factor_screen(
                    limit=limit, lookback=lookback, horizon=horizon,
                    exclude_st=exclude_st, exclude_limit_up=exclude_limit,
                    threshold=threshold, market=market,
                    neutralize=neutralize, industry_neutral=neutralize,
                    workers=10 if market == "us" else 4,
                    progress_cb=progress,
                    cancel_event=self._factor_cancel)
                self._factor_queue.put(("done", result))
            except factor_engine.Cancelled:
                self._factor_queue.put(("cancelled",))
            except Exception as e:
                self._factor_queue.put(("error", str(e)))

        threading.Thread(target=work, daemon=True).start()

    def _factor_cancel_cmd(self):
        if not self._factor_busy:
            return
        self._factor_cancel.set()
        self.factor_cancel_btn.configure(state="disabled")
        self.factor_status_var.set("正在取消 (等待当前网络请求结束)...")

    def _factor_pump(self):
        try:
            while True:
                item = self._factor_queue.get_nowait()
                kind = item[0]
                if kind == "progress":
                    self.factor_status_var.set(item[1])
                elif kind == "done":
                    self._factor_done(item[1])
                elif kind == "error":
                    self._factor_error(item[1])
                elif kind == "cancelled":
                    self._factor_cancelled()
                elif kind == "industry":
                    self._factor_apply_industry(item[1])
                elif kind == "concept":
                    self._factor_apply_concepts(item[1])
        except queue.Empty:
            pass
        try:
            self.root.after(300, self._factor_pump)
        except Exception:
            pass

    def _factor_done(self, result):
        self.factor_rows = result.get("stocks") or []
        self.factor_stats = result.get("factor_stats") or []
        self.factor_meta = result.get("meta") or {}
        self.factor_wf = result.get("walk_forward") or {}
        self.factor_vol_stats = result.get("volume_analysis") or {}
        self.factor_calibration = result.get("calibration") or []
        self.factor_sort_col = None
        self.factor_sort_desc = True
        self.factor_stat_sort_col = None
        self.factor_stat_sort_desc = True
        self._update_factor_stat_headings()
        self._update_factor_result_headings()
        self._render_factor_stats()
        self._render_factor_results()
        self._factor_busy = False
        self.factor_run_btn.configure(state="normal")
        self.factor_cancel_btn.configure(state="disabled")
        self.factor_status_var.set(self._factor_summary_text())
        self._save_config()
        self._start_factor_industry_fill()

    def _factor_error(self, msg):
        _LOG.warning("因子选股失败: %s", msg)
        self._factor_busy = False
        self.factor_run_btn.configure(state="normal")
        self.factor_cancel_btn.configure(state="disabled")
        self.factor_status_var.set(f"运行失败: {msg}")

    def _factor_cancelled(self):
        self._factor_busy = False
        self.factor_run_btn.configure(state="normal")
        self.factor_cancel_btn.configure(state="disabled")
        self.factor_status_var.set("已取消")

    def _factor_summary_text(self):
        meta = self.factor_meta or {}
        wf = self.factor_wf or {}
        oos = (wf.get("oos") or {}).get("mean_ic")
        eq = (wf.get("equal_oos") or {}).get("mean_ic")
        parts = [f"候选 {len(self.factor_rows)} 只",
                 f"入选因子 {meta.get('selected', 0)}/{len(self.factor_stats)}",
                 f"截至 {meta.get('asof') or '--'}"]
        n_strong = sum(1 for r in self.factor_rows if r.get("advice") == "强候选")
        n_buy = sum(1 for r in self.factor_rows if r.get("advice") in ("强候选", "候选"))
        n_caution = sum(1 for r in self.factor_rows if r.get("advice") == "谨慎候选")
        parts.append(f"次日买入候选 {n_buy}（强 {n_strong}，谨慎 {n_caution}）")
        if oos is not None:
            parts.append(f"{'诊断IC' if meta.get('fallback') else '样本外IC'} {oos:+.3f}")
        if meta.get("fallback"):
            parts.append("样本外诊断")
        folds = [f for f in (wf.get("folds") or []) if f.get("ic") is not None]
        if folds:
            pos = sum(1 for f in folds if f["ic"] > 0)
            parts.append(f"滚动折 {pos}/{len(folds)} 正")
        calib = getattr(self, "factor_calibration", []) or []
        top_cal = next((c for c in calib if str(c.get("bucket", "")).startswith("80")), None)
        if top_cal and top_cal.get("mean_ret") is not None:
            scope = meta.get("calibration_scope") or "全样本"
            parts.append(f"{scope}80-100分次日 {top_cal['mean_ret'] * 100:+.2f}%"
                         f"/胜率 {top_cal.get('hit', 0) * 100:.0f}%")
        if meta.get("industry_neutral"):
            parts.append("行业+规模中性")
        elif meta.get("neutralize"):
            parts.append("规模中性")
        if meta.get("ensemble"):
            parts.append("多窗口集成 " + "/".join(str(x) for x in meta["ensemble"]))
        if meta.get("regime_blend"):
            parts.append("行情分状态加权")
        if meta.get("market_regime") == "down":
            parts.append("指数<MA20")
        if eq is not None:
            parts.append(f"等权基准 {eq:+.3f}")
        pf = wf.get("portfolio") or {}
        if pf.get("n_dates") and not meta.get("fallback"):
            parts.append(f"Top{pf['top_k']} {pf['cum']:+.1%} vs {pf['bench_cum']:+.1%}")
            if pf.get("sharpe") is not None:
                parts.append(f"夏普 {pf['sharpe']:.2f}")
        if meta.get("elapsed") is not None:
            parts.append(f"{meta['elapsed']:.0f}s")
        text = " · ".join(parts)
        warns = list(meta.get("warnings") or [])
        if warns:
            text += " · " + "；".join(warns)
        return text

    def _show_volume_analysis(self):
        st = self.factor_vol_stats or {}
        if not st.get("n_pairs"):
            messagebox.showinfo("提示", "请先运行一次因子选股，再查看量能回测")
            return
        win = tk.Toplevel(self.root)
        win.configure(bg=BG_ROOT)
        win.title("量能回测 · 当日量/前2日量")
        win.geometry("760x620")
        win.transient(self.root)
        tf = ttk.Frame(win, padding=(8, 6))
        tf.pack(fill="both", expand=True)
        text = tk.Text(tf, wrap="word", font=("Consolas", 9),
                       background=BG_PANEL, foreground=FG_TEXT, insertbackground=FG_TEXT,
                       relief="flat", padx=10, pady=8, selectbackground=ACCENT,
                       selectforeground=BG_ROOT)
        vsb = ttk.Scrollbar(tf, orient="vertical", command=text.yview)
        text.configure(yscrollcommand=vsb.set)
        text.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        text.tag_configure("h", font=("Microsoft YaHei", 11, "bold"), spacing1=10)
        text.tag_configure("buy", foreground=COLOR_UP_DEFAULT)
        text.tag_configure("muted", foreground=FG_MUTED)
        text.tag_configure("warn", foreground=ACCENT)
        lines = []
        add = lambda tag, line: lines.append((tag, line))
        add("h", "量能回测：当日成交量 / 前2日成交量")
        add("muted", f"样本：{st.get('n_dates', 0)} 个交易日 · "
                     f"{st.get('n_pairs', 0):,} 个样本对")
        base = st.get("baseline")
        hit = st.get("hit")
        add("muted", f"基准次日收益 {('--' if base is None else f'{base:+.2%}')}  ·  "
                     f"基准命中率 {('--' if hit is None else f'{hit:.1%}')}")
        add("muted", f"日度 RankIC {st.get('mean_ic') if st.get('mean_ic') is None else f'{st[chr(109)+chr(101)+chr(97)+chr(110)+chr(95)+chr(105)+chr(99)]:+.3f}'}  ·  "
                     f"ICIR {('--' if st.get('icir') is None else f'{st[chr(105)+chr(99)+chr(105)+chr(114)]:+.2f}')}  ·  "
                     f"t {('--' if st.get('t') is None else f'{st[chr(116)]:+.2f}')}")
        add("h", "分桶统计（按量/前2日倍数）")
        add("muted", f"{'区间':<12}{'样本':>10}{'平均收益':>12}{'命中率':>10}{'超额':>12}{'t':>8}")
        for b in st.get("buckets") or []:
            add("muted", f"{b['range']:<12}{b['n']:>10}{self._fmt_eval_pct(b.get('mean')):>12}"
                         f"{self._fmt_eval_hit(b.get('hit')):>10}{self._fmt_eval_pct(b.get('excess')):>12}"
                         f"{self._fmt_eval_t(b.get('t')):>8}")
        add("h", "阈值扫描（≥N倍）")
        add("muted", f"{'阈值':<10}{'样本':>10}{'平均收益':>12}{'命中率':>10}{'超额':>12}{'t':>8}")
        for b in st.get("thresholds") or []:
            add("muted", f"≥{b['threshold']:<9g}{b['n']:>10}{self._fmt_eval_pct(b.get('mean')):>12}"
                         f"{self._fmt_eval_hit(b.get('hit')):>10}{self._fmt_eval_pct(b.get('excess')):>12}"
                         f"{self._fmt_eval_t(b.get('t')):>8}")
        best = st.get("best")
        add("h", "回测结论")
        if best:
            add("buy", f"推荐关注：放量 ≥{best['threshold']:g} 倍  "
                       f"（样本 {best['n']:,}，平均 {self._fmt_eval_pct(best.get('mean'))}，"
                       f"超额 {self._fmt_eval_pct(best.get('excess'))}，t={self._fmt_eval_t(best.get('t'))}）")
        else:
            add("warn", "没有阈值同时满足样本量与正超额，暂不建议单独作为买入指标")
        add("warn", "说明：这是历史横截面统计，不是严格回测；不同市场/周期的最优倍数可能不同，"
                    "请结合因子评分、MA20 与消息面使用。")
        text.configure(state="normal")
        for tag, line in lines:
            text.insert("end", line + "\n", tag)
        text.configure(state="disabled")

    def _show_factor_logic(self):
        """因子逻辑质检: 统计证据与金融先验是否一致, 冲突项单独列出。"""
        if not self.factor_stats:
            messagebox.showinfo("逻辑质检", "请先运行因子选股", parent=self.root)
            return
        win = tk.Toplevel(self.root)
        win.configure(bg=BG_ROOT)
        win.title("因子逻辑质检")
        win.geometry("980x600")
        hdr = ttk.Frame(win, padding=(10, 8))
        hdr.pack(fill="x")
        n_ok = sum(1 for r in self.factor_stats if r.get("logic") == "一致")
        n_bad = sum(1 for r in self.factor_stats if r.get("logic") == "冲突")
        n_na = sum(1 for r in self.factor_stats if r.get("logic") == "无先验")
        ttk.Label(hdr, text=f"逻辑一致 {n_ok} · 逻辑冲突 {n_bad} · 无先验 {n_na}",
                  font=("Microsoft YaHei", 10, "bold")).pack(side="left")
        txt_var = tk.StringVar(value="冲突 = 统计方向与金融先验相反（t<2.5 时直接剔除，t≥2.5 保留但降权）")
        ttk.Label(hdr, textvariable=txt_var, foreground=FG_MUTED).pack(side="right")

        tf = ttk.Frame(win, padding=(10, 2))
        tf.pack(fill="both", expand=True)
        cols = ("name", "cat", "ic", "t", "logic", "turn", "fdr", "weight", "status", "thesis")
        headers = ("因子", "类别", "平均IC", "t值", "逻辑", "换手", "FDR q", "权重", "状态", "金融逻辑")
        widths = (136, 56, 66, 50, 58, 54, 58, 58, 150, 280)
        tree = ttk.Treeview(tf, columns=cols, show="headings")
        for c, h, w in zip(cols, headers, widths):
            tree.heading(c, text=h)
            tree.column(c, width=w, anchor="w" if c in ("name", "cat", "logic", "status", "thesis") else "e")
        vsb = ttk.Scrollbar(tf, orient="vertical", command=tree.yview)
        tree.configure(yscrollcommand=vsb.set)
        tree.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        tree.tag_configure("ok", foreground=COLOR_DOWN_DEFAULT)
        tree.tag_configure("bad", foreground=COLOR_UP_DEFAULT)
        tree.tag_configure("na", foreground=FG_MUTED)
        order = {"冲突": 0, "一致": 1, "无先验": 2}
        for r in sorted(self.factor_stats,
                        key=lambda x: (order.get(x.get("logic"), 3),
                                       -abs(x.get("weight") or 0))):
            ic = r.get("mean_ic")
            t = r.get("t")
            logic = r.get("logic") or "无先验"
            tree.insert("", "end", values=(
                r.get("label"), r.get("category_label"),
                "--" if ic is None else f"{ic:+.4f}",
                "--" if t is None else f"{t:+.1f}",
                logic,
                "--" if r.get("turnover") is None else f"{r['turnover']:.2f}",
                "--" if r.get("fdr") is None else f"{r['fdr']:.2f}",
                f"{(r.get('weight') or 0) * 100:+.1f}%",
                r.get("status") or "", r.get("thesis") or "—",
            ), tags=({"冲突": "bad", "一致": "ok"}.get(logic, "na"),))
        ttk.Label(win, text="先验方向定义在 factor_engine.FACTOR_PRIOR，可自行调整；"
                           "冲突且 t≥2.5 的因子会保留但权重×0.8",
                  foreground=FG_MUTED, padding=(10, 4)).pack(fill="x")

    def _export_llm_prompt(self):
        """导出给大模型的因子研究提示词 + 当前统计摘要, 用作候选因子生成/质检。"""
        if not self.factor_stats:
            messagebox.showinfo("LLM提示词", "请先运行因子选股", parent=self.root)
            return
        meta = self.factor_meta or {}
        wf = self.factor_wf or {}
        lines = [
            "你是 A 股量化研究员。下面是本地因子引擎的实际统计结果。",
            "任务：",
            "1) 判断入选因子的金融逻辑是否成立（不是只堆统计显著性）；",
            "2) 指出哪些因子可能是数据噪声/巧合/重复暴露；",
            "3) 给出 3-5 个有金融叙事支撑的新候选因子（写明公式、方向假设、"
            "适用市场状态、失效风险）；",
            "4) 对每个候选给出可验证的检验方式（RankIC/分层/样本外）。",
            "",
            f"市场: {meta.get('universe_label')}  样本: {meta.get('n_symbols')} 只 × "
            f"{meta.get('n_dates')} 日  预测周期: {meta.get('horizon')} 日",
            f"入选因子: {meta.get('selected')}  t门槛: {meta.get('t_gate')}  "
            f"样本外IC: {(wf.get('oos') or {}).get('mean_ic')}  "
            f"信号模式: {'全样本诊断' if meta.get('fallback') else '训练/测试切分'}",
            "",
            "== 入选因子 ==",
        ]
        rows = [r for r in self.factor_stats if (r.get("weight") or 0)]
        for r in sorted(rows, key=lambda x: -abs(x.get("weight") or 0)):
            lines.append(
                f"- {r['label']}（{r['category_label']}）IC={r['mean_ic']:+.4f} "
                f"t={r['t']:+.1f} 权重={r['weight'] * 100:+.1f}% "
                f"逻辑={r.get('logic')} | {r.get('thesis') or ''}")
        lines += ["", "== 被剔除但因逻辑冲突而值得复核 =="]
        bad = [r for r in self.factor_stats
               if r.get("logic") == "冲突" and not (r.get("weight") or 0)]
        for r in bad[:15]:
            lines.append(f"- {r['label']} IC={r['mean_ic']:+.4f} t={r['t']:+.1f} "
                         f"状态={r.get('status')} | {r.get('thesis') or ''}")
        if not bad:
            lines.append("- 无")
        lines += ["", "== 全部因子统计 ==",
                  "因子,类别,平均IC,ICIR,t,覆盖率,近20日IC,逻辑,权重,状态"]
        for r in self.factor_stats:
            fmt = lambda v, d=4: "" if v is None else f"{v:+.{d}f}"
            lines.append(",".join([
                str(r.get("label")), str(r.get("category_label")),
                fmt(r.get("mean_ic")), fmt(r.get("icir"), 2), fmt(r.get("t"), 2),
                f"{(r.get('coverage') or 0) * 100:.0f}%", fmt(r.get("recent_ic")),
                str(r.get("logic")), f"{(r.get('weight') or 0) * 100:+.1f}%",
                str(r.get("status")),
            ]))
        text = "\n".join(lines)
        out = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                           f"llm_factor_prompt_{time.strftime('%Y%m%d_%H%M')}.txt")
        try:
            with open(out, "w", encoding="utf-8") as f:
                f.write(text)
        except Exception as e:
            messagebox.showerror("导出失败", str(e), parent=self.root)
            return
        win = tk.Toplevel(self.root)
        win.configure(bg=BG_ROOT)
        win.title("LLM 因子研究提示词")
        win.geometry("820x620")
        ttk.Label(win, text=f"已保存 → {out}（复制后可粘贴给任意大模型）",
                  foreground=FG_MUTED, padding=(10, 6)).pack(fill="x")
        tf = ttk.Frame(win, padding=(10, 0))
        tf.pack(fill="both", expand=True)
        box = tk.Text(tf, wrap="word", font=("Consolas", 9),
                      background=BG_PANEL, foreground=FG_TEXT,
                      insertbackground=FG_TEXT, relief="flat", padx=10, pady=8,
                      selectbackground=ACCENT, selectforeground=BG_ROOT)
        vsb = ttk.Scrollbar(tf, orient="vertical", command=box.yview)
        box.configure(yscrollcommand=vsb.set)
        box.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        box.insert("1.0", text)
        btns = ttk.Frame(win, padding=(10, 6))
        btns.pack(fill="x")
        ttk.Button(btns, text="复制全文", style="Accent.TButton",
                   command=lambda: self._copy_text(text)).pack(side="left")
        ttk.Label(btns, text="提示词只包含统计摘要，不含任何行情原始数据",
                  foreground=FG_MUTED).pack(side="right")

    def _fmt_eval_pct(self, v):
        return "--" if v is None else f"{v:+.2%}"

    def _fmt_eval_hit(self, v):
        return "--" if v is None else f"{v:.1%}"

    def _fmt_eval_t(self, v):
        return "--" if v is None else f"{v:+.2f}"

    def _start_factor_industry_fill(self):
        rows = self.factor_rows[:50]
        if not rows:
            return

        def work():
            mapping = {}
            cmap = {}

            def one(r):
                sym = r.get("symbol")
                ind = r.get("industry")
                if ind in (None, "", "…", "—"):
                    try:
                        ind = fetch_industry(sym)
                    except Exception:
                        ind = "—"
                c = classify_symbol(sym or "")
                if c and c[2] in ("sh", "sz", "bj"):
                    ctext = concepts_text(fetch_concepts(sym))
                    if ctext == "—":
                        ctext = ind if ind not in (None, "", "…", "—") else "—"
                else:
                    ctext = ind if ind not in (None, "", "…", "—") else "—"
                return sym, ind, ctext

            with ThreadPoolExecutor(max_workers=12) as ex:
                for sym, ind, ctext in ex.map(one, rows):
                    if sym:
                        mapping[sym] = ind
                        cmap[sym] = ctext
            self._factor_queue.put(("industry", mapping))
            self._factor_queue.put(("concept", cmap))

        threading.Thread(target=work, daemon=True).start()

    def _factor_apply_industry(self, mapping):
        if not mapping:
            return
        for r in self.factor_rows:
            ind = mapping.get(r.get("symbol"))
            if ind:
                r["industry"] = ind
        _save_industry_cache()
        self._render_factor_results()

    def _factor_apply_concepts(self, mapping):
        if not mapping:
            return
        for r in self.factor_rows:
            txt = mapping.get(r.get("symbol"))
            if txt:
                r["concepts_text"] = txt
        _save_concept_cache()
        self._render_factor_results()

    def _factor_stat_sort_value(self, r, col):
        key = {"name": "label", "category": "category_label", "mean_ic": "mean_ic",
               "icir": "icir", "t": "t", "coverage": "coverage",
               "recent_ic": "recent_ic", "win_rate": "win_rate",
               "direction": "sign", "logic": "logic", "weight": "weight", "status": "status"}.get(col)
        val = r.get(key)
        if col in ("mean_ic", "icir", "t", "coverage", "recent_ic",
                   "win_rate", "direction", "weight"):
            return val
        return val or ""

    def _apply_factor_stats_sort(self):
        col = self.factor_stat_sort_col
        if not col or not self.factor_stats:
            return
        keyed = [(self._factor_stat_sort_value(r, col), r) for r in self.factor_stats]
        present = [(v, r) for v, r in keyed if v is not None]
        missing = [r for v, r in keyed if v is None]
        present.sort(key=lambda t: t[0], reverse=self.factor_stat_sort_desc)
        self.factor_stats = [r for _v, r in present] + missing

    def _update_factor_stat_headings(self):
        for c in self.factor_stat_cols:
            base = self.factor_stat_headers[c]
            if c == self.factor_stat_sort_col:
                self.fstats_tree.heading(c, text=base + (" ▼" if self.factor_stat_sort_desc else " ▲"))
            else:
                self.fstats_tree.heading(c, text=base)

    def _sort_factor_stats(self, col):
        if self.factor_stat_sort_col == col:
            self.factor_stat_sort_desc = not self.factor_stat_sort_desc
        else:
            self.factor_stat_sort_col = col
            self.factor_stat_sort_desc = True
        self._apply_factor_stats_sort()
        self._update_factor_stat_headings()
        self._render_factor_stats()

    def _render_factor_stats(self):
        self.fstats_tree.delete(*self.fstats_tree.get_children())
        for r in self.factor_stats:
            ic = r.get("mean_ic")
            icir = r.get("icir")
            t = r.get("t")
            recent = r.get("recent_ic")
            win = r.get("win_rate")
            sign = r.get("sign") or 0
            w = r.get("weight") or 0.0
            vals = (
                r.get("label") or r.get("key") or "",
                r.get("category_label") or "",
                "--" if ic is None else f"{ic:+.4f}",
                "--" if icir is None else f"{icir:+.2f}",
                "--" if t is None else f"{t:+.1f}",
                f"{(r.get('coverage') or 0) * 100:.0f}%",
                "--" if recent is None else f"{recent:+.4f}",
                "--" if win is None else f"{win * 100:.0f}%",
                "正向" if sign > 0 else ("反向" if sign < 0 else "—"),
                r.get("logic") or "—",
                f"{w * 100:+.1f}%",
                r.get("status") or "",
            )
            tags = ("sel",) if w else ("off",)
            self.fstats_tree.insert("", "end", iid=r.get("key"), values=vals, tags=tags)

    def _factor_result_sort_value(self, r, col):
        if col in ("rank", "price", "pct", "score", "coverage"):
            return r.get(col)
        if col == "ma":
            return len(r.get("ma_above") or [])
        if col == "vol2":
            return r.get("vol_prev2")
        if col == "advice":
            return {"强候选": 5, "候选": 4, "谨慎候选": 3,
                    "观察": 2, "回避": 1, "数据不足": 0}.get(r.get("advice"), 0)
        if col == "evidence":
            return 1 if r.get("evidence") == "正向" else 0
        cat_key = {"mom": "momentum", "trend": "trend", "vol": "volatility",
                   "liq": "liquidity", "flow": "flow", "value": "value",
                   "pattern": "pattern",
                   "market": "market", "ind": "indicator"}.get(col)
        if cat_key:
            return (r.get("cat_scores") or {}).get(cat_key)
        if col == "pe":
            return r.get("pe_ttm")
        if col == "pb":
            return r.get("pb_mrq")
        if col in ("flow1", "flow5", "flow20", "sup5"):
            return {"flow1": r.get("flow_main_1"), "flow5": r.get("flow_main_5"),
                    "flow20": r.get("flow_main_20"),
                    "sup5": r.get("flow_super_5")}.get(col)
        if col == "lhb":
            return r.get("lhb_net_20")
        return r.get(col) or ""

    def _apply_factor_result_sort(self):
        col = self.factor_sort_col
        if not col or not self.factor_rows:
            return
        keyed = [(self._factor_result_sort_value(r, col), r) for r in self.factor_rows]
        present = [(v, r) for v, r in keyed if v is not None]
        missing = [r for v, r in keyed if v is None]
        present.sort(key=lambda t: t[0], reverse=self.factor_sort_desc)
        self.factor_rows = [r for _v, r in present] + missing

    def _update_factor_result_headings(self):
        for c in self.factor_cols:
            base = self.factor_headers[c]
            if c == self.factor_sort_col:
                self.factor_tree.heading(c, text=base + (" ▼" if self.factor_sort_desc else " ▲"))
            else:
                self.factor_tree.heading(c, text=base)

    def _sort_factor_results(self, col):
        if self.factor_sort_col == col:
            self.factor_sort_desc = not self.factor_sort_desc
        else:
            self.factor_sort_col = col
            self.factor_sort_desc = True
        self._apply_factor_result_sort()
        self._update_factor_result_headings()
        self._render_factor_results()

    def _eval_selected_factor(self):
        sel = self.factor_tree.selection()
        if not sel:
            messagebox.showinfo("提示", "请先在结果表中选择一只标的")
            return
        vals = self.factor_tree.item(sel[0], "values")
        if len(vals) >= 2:
            self._open_evaluation(str(vals[1]))

    def _factor_show_n(self):
        try:
            return max(20, min(100, int(self.factor_show_var.get())))
        except (TypeError, ValueError):
            return 50

    def _render_factor_results(self):
        self.factor_tree.delete(*self.factor_tree.get_children())
        if not self.factor_rows:
            return
        rows = self.factor_rows
        if self.factor_buy_only_var.get():
            rows = [r for r in rows if r.get("advice") in ("强候选", "候选")]
        vol_filter = getattr(self, "factor_vol", "全部") or "全部"
        if vol_filter != "全部":
            def vol_ok(r):
                v = r.get("vol_prev2")
                if v is None:
                    return False
                if vol_filter == "≈1倍(0.8~1.2)":
                    return 0.8 <= v <= 1.2
                if vol_filter == "0.5~1.5倍":
                    return 0.5 <= v <= 1.5
                if vol_filter.startswith("放量≥"):
                    try:
                        th = float(vol_filter.replace("放量≥", "").replace("倍", ""))
                    except ValueError:
                        return True
                    return v >= th
                if vol_filter == "缩量≤0.8倍":
                    return v <= 0.8
                return True
            rows = [r for r in rows if vol_ok(r)]
        ma_filter = getattr(self, "factor_ma", "全部") or "全部"
        if ma_filter != "全部":
            def ma_ok(r):
                dev = r.get("ma_dev") or {}
                try:
                    period = int(ma_filter.replace("站上MA", "").replace("跌破MA", ""))
                except ValueError:
                    return True
                val = dev.get(period)
                if val is None:
                    return False
                return val >= 0 if ma_filter.startswith("站上MA") else val < 0
            rows = [r for r in rows if ma_ok(r)]
        cat_keys = (("mom", "momentum"), ("trend", "trend"), ("vol", "volatility"),
                    ("liq", "liquidity"), ("flow", "flow"), ("value", "value"),
                    ("pattern", "pattern"), ("market", "market"),
                    ("ind", "indicator"))

        def cat_text(r, key):
            v = (r.get("cat_scores") or {}).get(key)
            return "--" if v is None else f"{v:.0f}"

        def fpct(v):
            return "--" if v is None else f"{v * 100:+.1f}%"

        def fpersist(v):
            return "--" if v is None else f"{v + 0.5:.0%}"

        def lhb_text(r):
            v = r.get("lhb_net_20")
            if v is None:
                return "--"
            txt = f"{v:+.2f}%"
            d = r.get("lhb_days_20")
            if d is not None:
                txt += f" {d * 20:.0f}天"
            return txt

        adv_short = {"强候选": "★强候选", "候选": "候选", "谨慎候选": "谨慎",
                     "观察": "观察", "回避": "回避", "数据不足": "数据不足"}
        adv_tag = {"强候选": "adv_strong", "候选": "adv_buy",
                   "谨慎候选": "adv_caution", "回避": "adv_avoid",
                   "数据不足": "adv_avoid"}
        # iid 用行在 self.factor_rows 中的下标, 便于拖动排序后写回顺序
        id_to_idx = {id(r): i for i, r in enumerate(self.factor_rows)}
        for r in rows[:self._factor_show_n()]:
            score = r.get("score")
            pct = r.get("pct")
            label = "up" if (pct or 0) > 0 else ("down" if (pct or 0) < 0 else "flat")
            advice = r.get("advice") or "观察"
            tags = ((adv_tag[advice],) if advice in adv_tag else ()) + (label,)
            _mkt = r.get("market")
            if _mkt == "crypto":
                pf = fmt_crypto_price
            elif _mkt == "etf" or is_etf(r.get("symbol") or r.get("code") or ""):
                pf = lambda v: "--" if v is None else f"{v:.3f}"
            else:
                pf = fmt_price
            vals = (
                r.get("rank") or "",
                r.get("code") or "",
                r.get("name") or "",
                pf(r.get("price")),
                fmt_pct(pct),
                "--" if r.get("pe_ttm") is None else f"{r['pe_ttm']:.1f}",
                "--" if r.get("pb_mrq") is None else f"{r['pb_mrq']:.2f}",
                "--" if score is None else f"{score:.1f}",
                r.get("ma_status") or "—",
                "--" if r.get("vol_prev2") is None else f"{r['vol_prev2']:.2f}x",
                adv_short.get(advice, advice),
                r.get("evidence") or "—",
                fpct(r.get("flow_main_1")),
                fpct(r.get("flow_main_5")),
                fpct(r.get("flow_main_20")),
                fpct(r.get("flow_super_5")),
                lhb_text(r),
            ) + tuple(cat_text(r, k) for _c, k in cat_keys) + (
                r.get("top") or "—",
                r.get("industry") or "—",
                r.get("concepts_text") or "…",
                r.get("asof") or "—",
            )
            self.factor_tree.insert("", "end", iid=f"f{id_to_idx.get(id(r), -1)}",
                                    values=vals, tags=tags)

    def _export_factor_csv(self):
        rows = getattr(self, "factor_rows", [])
        if not rows:
            messagebox.showinfo("导出", "当前没有因子选股结果，请先运行", parent=self.root)
            return
        headers = ["排名", "代码", "名称", "市场", "现价", "涨跌幅%", "PE", "PB", "因子得分",
                   "均线", "量/前2日", "次日建议", "模型证据",
                   "主力1日%", "主力5日%", "主力20日%", "超大单5日%",
                   "龙虎榜净买占成交额%", "龙虎榜上榜天数20日",
                   "动量", "趋势", "波动", "流动性", "资金流", "估值", "形态",
                   "市场分", "指标分", "主要贡献", "行业", "概念/板块", "数据日"]
        mkt_label = {"a": "A股", "etf": "ETF", "us": "美股", "crypto": "加密"}
        data = []
        for r in sorted(rows, key=lambda x: x.get("score") or -1, reverse=True):
            cat = r.get("cat_scores") or {}
            data.append([
                r.get("rank"), r.get("code"), r.get("name"),
                mkt_label.get(r.get("market"), r.get("market")),
                r.get("price"), r.get("pct"),
                None if r.get("pe_ttm") is None else round(r["pe_ttm"], 2),
                None if r.get("pb_mrq") is None else round(r["pb_mrq"], 2),
                r.get("score"),
                r.get("ma_status"), r.get("vol_prev2"),
                r.get("advice"), r.get("evidence"),
                *(None if r.get(k) is None else round(r[k] * 100, 2)
                  for k in ("flow_main_1", "flow_main_5", "flow_main_20",
                            "flow_super_5")),
                None if r.get("lhb_net_20") is None else round(r["lhb_net_20"], 3),
                None if r.get("lhb_days_20") is None else round(r["lhb_days_20"] * 20),
                cat.get("momentum"), cat.get("trend"), cat.get("volatility"),
                cat.get("liquidity"), cat.get("flow"), cat.get("value"),
                cat.get("pattern"), cat.get("market"), cat.get("indicator"),
                r.get("top"), r.get("industry"), r.get("concepts_text"),
                r.get("asof"),
            ])
        mkt = getattr(self, "factor_market", "all")
        path = export_rows_csv(
            self.root, "导出因子选股结果",
            f"factor_{mkt}_{time.strftime('%Y%m%d_%H%M')}.csv", headers, data)
        if path:
            self.factor_status_var.set(f"已导出 {len(data)} 行 → {path}")

    def _open_factor_detail(self, _event):
        sel = self.factor_tree.selection()
        if not sel:
            return
        vals = self.factor_tree.item(sel[0], "values")
        if len(vals) < 2:
            return
        c = classify_symbol(str(vals[1]))
        if c:
            webbrowser.open(detail_url(c[2], c[1]))

    def _on_factor_right_click(self, event):
        row = self.factor_tree.identify_row(event.y)
        if not row:
            return
        self.factor_tree.selection_set(row)
        vals = self.factor_tree.item(row, "values")
        if len(vals) >= 2:
            self._show_context_menu(event, str(vals[1]))

    # ================ 币安交易 ================
    def _build_binance_tab(self):
        top = FlowFrame(self.tab_binance, padding=(8, 6))
        top.pack(fill="x")
        add = top.add
        add(ttk.Label(top, text="币安现货", font=("Microsoft YaHei", 10, "bold")))
        add(ttk.Label(top, text="环境"))
        self.bn_env_var = tk.StringVar(value="测试网")
        add(ttk.Combobox(top, textvariable=self.bn_env_var, width=7,
                         state="readonly", values=("测试网", "实盘")))
        add(ttk.Label(top, text="API Key"))
        self.bn_key_var = tk.StringVar()
        add(ttk.Entry(top, textvariable=self.bn_key_var, width=24))
        add(ttk.Label(top, text="Secret"))
        self.bn_secret_var = tk.StringVar()
        add(ttk.Entry(top, textvariable=self.bn_secret_var, width=24, show="*"))
        self.bn_live_ok_var = tk.BooleanVar(value=False)
        add(ttk.Checkbutton(top, text="我确认实盘风险",
                            variable=self.bn_live_ok_var))
        add(ttk.Button(top, text="连接", style="Accent.TButton",
                       command=self._bn_connect))
        add(ttk.Button(top, text="刷新账户", command=self._bn_refresh_account))
        self.bn_live_var = tk.BooleanVar(value=False)
        add(ttk.Checkbutton(top, text="实时(1秒)", variable=self.bn_live_var,
                            command=self._bn_toggle_live))

        row2 = FlowFrame(self.tab_binance, padding=(8, 0))
        row2.pack(fill="x")
        add2 = row2.add
        add2(ttk.Label(row2, text="总金额(USDT)"))
        self.bn_total_var = tk.StringVar(value="200")
        add2(ttk.Entry(row2, textvariable=self.bn_total_var, width=8))
        add2(ttk.Label(row2, text="单笔上限"))
        self.bn_cap_var = tk.StringVar(value="200")
        add2(ttk.Entry(row2, textvariable=self.bn_cap_var, width=8))
        add2(ttk.Label(row2, text="最多笔数"))
        self.bn_orders_var = tk.StringVar(value="3")
        add2(ttk.Entry(row2, textvariable=self.bn_orders_var, width=5))
        add2(ttk.Button(row2, text="从因子结果生成", command=self._bn_generate_plan))
        add2(ttk.Button(row2, text="预检", command=self._bn_precheck))
        add2(ttk.Button(row2, text="执行", style="Accent.TButton",
                        command=self._bn_execute))
        add2(ttk.Button(row2, text="撤销全部挂单", command=self._bn_cancel_all))

        self.bn_status_var = tk.StringVar(
            value="未连接。Key/Secret 可留空，自动读取环境变量 "
                  "BINANCE_API_KEY / BINANCE_API_SECRET")
        ttk.Label(self.tab_binance, textvariable=self.bn_status_var,
                  foreground=FG_MUTED, padding=(8, 2)).pack(fill="x")
        self.bn_asset_summary_var = tk.StringVar(value="资产：未连接")
        ttk.Label(self.tab_binance, textvariable=self.bn_asset_summary_var,
                  font=("Microsoft YaHei", 10, "bold"),
                  padding=(8, 2)).pack(fill="x")

        paned = ttk.Panedwindow(self.tab_binance, orient="horizontal")
        paned.pack(fill="both", expand=True, padx=8, pady=(4, 6))
        lf = ttk.LabelFrame(paned, text="交易计划（默认只预检，不真实下单）",
                            padding=(4, 2))
        bcols = ("symbol", "side", "quote", "price", "qty", "reason", "status")
        bheaders = ("交易对", "方向", "金额USDT", "现价", "预估数量", "依据", "状态")
        bwidths = (116, 54, 82, 100, 120, 200, 170)
        self.bn_tree = ttk.Treeview(lf, columns=bcols, show="headings")
        for c, h, w in zip(bcols, bheaders, bwidths):
            self.bn_tree.heading(c, text=h)
            self.bn_tree.column(c, width=w,
                                anchor="e" if c in ("quote", "price", "qty") else "w")
        bvsb = ttk.Scrollbar(lf, orient="vertical", command=self.bn_tree.yview)
        self.bn_tree.configure(yscrollcommand=bvsb.set)
        self.bn_tree.pack(side="left", fill="both", expand=True)
        bvsb.pack(side="right", fill="y")
        self.bn_tree.tag_configure("ok", foreground=COLOR_DOWN_DEFAULT)
        self.bn_tree.tag_configure("bad", foreground=COLOR_UP_DEFAULT)
        paned.add(lf, weight=3)

        rf = ttk.LabelFrame(paned, text="资产 / P&L（市值按 USDT）", padding=(4, 2))
        acols = ("asset", "qty", "price", "value", "pct24", "pnl24",
                 "avg", "unreal", "pnl_pct")
        aheaders = ("资产", "数量", "价格USDT", "市值USDT", "24h%",
                    "24h盈亏", "均价", "未实现", "收益率")
        awidths = (62, 112, 92, 96, 62, 86, 96, 86, 70)
        self.bn_asset_tree = ttk.Treeview(rf, columns=acols, show="headings")
        for c, h, w in zip(acols, aheaders, awidths):
            self.bn_asset_tree.heading(c, text=h)
            self.bn_asset_tree.column(c, width=w,
                                      anchor="w" if c == "asset" else "e")
        avsb = ttk.Scrollbar(rf, orient="vertical",
                             command=self.bn_asset_tree.yview)
        self.bn_asset_tree.configure(yscrollcommand=avsb.set)
        self.bn_asset_tree.pack(side="left", fill="both", expand=True)
        avsb.pack(side="right", fill="y")
        self.bn_asset_tree.tag_configure("up", foreground=COLOR_UP_DEFAULT)
        self.bn_asset_tree.tag_configure("down", foreground=COLOR_DOWN_DEFAULT)
        self.bn_asset_tree.tag_configure("flat", foreground=FG_MUTED)
        paned.add(rf, weight=2)

        ttk.Label(self.tab_binance,
                  text="安全默认：测试网 + 只预检；实盘需勾选确认。"
                       "API 只开现货交易、关闭提现、绑定 IP。操作日志写入 binance.log",
                  foreground=FG_MUTED, padding=(8, 2)).pack(fill="x")

    def _bn_client_from_ui(self):
        if binance_exec is None:
            raise RuntimeError("未找到 executor.py（应与 stock_monitor.py 同目录）")
        key = self.bn_key_var.get().strip()
        sec = self.bn_secret_var.get().strip()
        testnet = self.bn_env_var.get() != "实盘"
        return binance_exec.BinanceClient(api_key=key or None,
                                          api_secret=sec or None,
                                          testnet=testnet)

    def _bn_log(self, text):
        """只写 binance.log，不在界面展示。"""
        _BN_LOG.info("%s", text)

    def _bn_run(self, fn):
        if self._bn_busy:
            return
        self._bn_busy = True
        self.bn_status_var.set("请求中…")

        def work():
            try:
                fn()
            except Exception as e:
                self._bn_queue.put(("error", str(e)))
            finally:
                self._bn_queue.put(("done", ""))

        threading.Thread(target=work, daemon=True).start()

    def _bn_pump(self):
        try:
            while True:
                kind, payload = self._bn_queue.get_nowait()
                if kind == "status":
                    self.bn_status_var.set(payload)
                elif kind == "log":
                    self._bn_log(payload)
                elif kind == "error":
                    self._bn_log("错误: " + payload)
                    self.bn_status_var.set("失败: " + payload[:90])
                elif kind == "client":
                    self.bn_client = payload
                elif kind == "plan":
                    self.bn_plan = payload
                    self._bn_render_plan()
                elif kind == "overview":
                    self._bn_render_overview(payload)
                elif kind == "overview_quiet":
                    self._bn_render_overview(payload, log=False)
                    self._bn_live_err = 0
                elif kind == "live_error":
                    self._bn_live_err += 1
                    if self._bn_live_err == 1:
                        self._bn_log("实时刷新失败: " + str(payload)[:120])
                    if self._bn_live_err >= 3:
                        self._bn_log("实时刷新连续失败，已自动停止")
                        self._bn_live_stop()
                elif kind == "account":
                    self._bn_log(payload)
                elif kind == "done":
                    self._bn_busy = False
        except queue.Empty:
            pass
        if not self._stop:
            self.root.after(300, self._bn_pump)

    def _bn_render_overview(self, data, log=True):
        if not hasattr(self, "bn_asset_tree"):
            return
        self.bn_asset_tree.delete(*self.bn_asset_tree.get_children())

        def num(v, nd=2, sign=False):
            if v is None:
                return "--"
            return f"{v:+,.{nd}f}" if sign else f"{v:,.{nd}f}"

        rows = data.get("rows") or []
        for r in rows:
            pct = r.get("pct24")
            tag = "flat" if not pct else ("up" if pct > 0 else "down")
            self.bn_asset_tree.insert("", "end", tags=(tag,), values=(
                r.get("asset"), num(r.get("qty"), 8), num(r.get("price"), 6),
                num(r.get("value")), "--" if pct is None else f"{pct:+.2f}%",
                num(r.get("pnl24"), 2, True), num(r.get("avg_cost"), 6),
                num(r.get("unrealized"), 2, True),
                "--" if r.get("pnl_pct") is None else f"{r['pnl_pct']:+.2f}%",
            ))
        total = data.get("total") or 0.0
        self.bn_asset_summary_var.set(
            f"总资产 {total:,.2f} USDT · 24h盈亏 {data.get('pnl24', 0):+,.2f} · "
            f"未实现 {data.get('unrealized', 0):+,.2f} · "
            f"已实现 {data.get('realized', 0):+,.2f} · 持仓 {len(rows)} 币种")
        if log:
            self._bn_log(f"资产刷新: 总市值 {total:,.2f} USDT, 24h "
                         f"{data.get('pnl24', 0):+,.2f} USDT")

    def _bn_render_plan(self):
        if not hasattr(self, "bn_tree"):
            return
        self.bn_tree.delete(*self.bn_tree.get_children())
        for it in self.bn_plan:
            tag = ""
            if "失败" in (it.status or "") or "不可" in (it.status or ""):
                tag = "bad"
            elif it.status in ("可执行", "预检通过", "已提交"):
                tag = "ok"
            self.bn_tree.insert("", "end", values=(
                it.symbol, it.side, f"{it.quote:.2f}",
                "--" if not it.price else f"{it.price:.8g}",
                "--" if not it.qty else f"{it.qty:.8g}",
                it.reason, it.status), tags=(tag,) if tag else ())

    def _bn_connect(self):
        try:
            c0 = self._bn_client_from_ui()
        except Exception as e:
            messagebox.showerror("币安", str(e), parent=self.root)
            return

        def fn():
            c = c0
            c.ping()
            c.sync_time()
            self._bn_queue.put(("client", c))
            lines = [f"网络: {'测试网' if c.testnet else '生产网'}"]
            if c.can_sign:
                acct = c.account()
                lines.append(f"账户类型: {acct.get('accountType')}")
                lines.append(f"可交易: {acct.get('canTrade')} · "
                             f"可提现: {acct.get('canWithdraw')}")
                if acct.get("canWithdraw"):
                    lines.append("⚠ API 允许提现，建议立即关闭提现权限")
                try:
                    usdt = next((b["free"] for b in c.balances()
                                 if b["asset"] == "USDT"), 0.0)
                    lines.append(f"USDT 可用: {usdt:.2f}")
                except Exception:
                    pass
                try:
                    ov = c.account_overview()
                    self._bn_queue.put(("overview", ov))
                    lines.append(f"总资产: {ov.get('total', 0):,.2f} USDT")
                except Exception as e:
                    lines.append(f"资产读取失败: {e}")
                self._bn_queue.put(("account", "\n".join(lines)))
            else:
                lines.append("未配置 Key：可生成计划/本地校验，不能测试下单")
                self._bn_queue.put(("account", "\n".join(lines)))
            self._bn_queue.put(("status",
                                "已连接 " + ("测试网" if c.testnet else "实盘")))
        self._bn_run(fn)

    def _bn_refresh_account(self):
        try:
            c0 = self.bn_client or self._bn_client_from_ui()
        except Exception as e:
            messagebox.showerror("币安", str(e), parent=self.root)
            return

        def fn():
            c = c0
            if not c.can_sign:
                self._bn_queue.put(("account", "未配置 Key，无法读取账户"))
                return
            c.sync_time()
            ov = c.account_overview(refresh_cost=True)
            self._bn_queue.put(("overview", ov))
            self._bn_queue.put(("client", c))
            self._bn_queue.put(("status", "资产已刷新"))
        self._bn_run(fn)

    # ---- 1 秒实时刷新（只读：余额 + 24h 行情，成本按 30 秒重算）----
    def _bn_toggle_live(self):
        if self.bn_live_var.get():
            self._bn_live_start()
        else:
            self._bn_live_stop()

    def _bn_live_start(self):
        if self._bn_live_job:
            return
        if not self.bn_client or not self.bn_client.can_sign:
            self.bn_live_var.set(False)
            self._bn_log("实时刷新需要先连接账户（配置 API Key）")
            return
        self._bn_live_err = 0
        self._bn_log("实时刷新开启：每 1 秒更新余额与价格")
        self._bn_live_tick()

    def _bn_live_stop(self):
        if self._bn_live_job:
            try:
                self.root.after_cancel(self._bn_live_job)
            except Exception:
                pass
            self._bn_live_job = None
        self.bn_live_var.set(False)
        self._bn_live_busy = False

    def _bn_live_tick(self):
        self._bn_live_job = None
        if not self.bn_live_var.get():
            return
        if self._bn_live_busy:
            self._bn_live_job = self.root.after(1000, self._bn_live_tick)
            return
        c = self.bn_client
        if not c or not c.can_sign:
            self._bn_live_stop()
            return
        self._bn_live_busy = True

        def work():
            try:
                ov = c.account_overview(refresh_cost=None, cost_ttl=30.0)
                self._bn_queue.put(("overview_quiet", ov))
            except Exception as e:
                self._bn_queue.put(("live_error", str(e)))
            finally:
                self._bn_live_busy = False

        threading.Thread(target=work, daemon=True).start()
        self._bn_live_job = self.root.after(1000, self._bn_live_tick)

    def _bn_generate_plan(self):
        rows = self.factor_rows
        if not rows:
            messagebox.showinfo("币安", "请先在「因子选股」里运行一次", parent=self.root)
            return
        try:
            total = float(self.bn_total_var.get())
            cap = float(self.bn_cap_var.get())
            orders = max(1, int(self.bn_orders_var.get()))
        except ValueError:
            messagebox.showwarning("参数错误", "总金额/单笔上限/最多笔数需为数字",
                                   parent=self.root)
            return

        try:
            c0 = self.bn_client or self._bn_client_from_ui()
        except Exception as e:
            messagebox.showerror("币安", str(e), parent=self.root)
            return

        def fn():
            c = c0
            plan = binance_exec.build_plan(c, rows, total, orders,
                                           max_order_quote=cap)
            self._bn_queue.put(("client", c))
            self._bn_queue.put(("plan", plan))
            self._bn_queue.put(("status",
                                f"已生成 {len(plan)} 笔计划，下一步点「预检」"))
        self._bn_run(fn)

    def _bn_precheck(self):
        if not self.bn_plan:
            messagebox.showinfo("币安", "请先生成交易计划", parent=self.root)
            return

        try:
            c0 = self.bn_client or self._bn_client_from_ui()
        except Exception as e:
            messagebox.showerror("币安", str(e), parent=self.root)
            return

        def fn():
            c = c0
            issues = binance_exec.validate_plan(c, self.bn_plan)
            self._bn_queue.put(("client", c))
            self._bn_queue.put(("plan", self.bn_plan))
            if c.can_sign:
                for it in self.bn_plan:
                    try:
                        c.test_order(symbol=it.symbol, side=it.side,
                                     quote_qty=it.quote, order_type="MARKET")
                        it.status = "预检通过"
                    except Exception as e:
                        it.status = f"预检失败: {e}"
            self._bn_queue.put(("plan", self.bn_plan))
            for msg in issues:
                self._bn_queue.put(("log", "预检: " + msg))
            if not c.can_sign:
                self._bn_queue.put(("status", "本地校验完成（未配置 Key，未发送测试单）"))
                return
            bad = [x for x in self.bn_plan if x.status.startswith("预检失败")]
            self._bn_queue.put(("status",
                                "预检完成，全部通过" if not bad
                                else f"预检完成，{len(bad)} 笔失败"))
        self._bn_run(fn)

    def _bn_execute(self):
        if not self.bn_plan:
            messagebox.showinfo("币安", "请先生成交易计划", parent=self.root)
            return
        live = self.bn_env_var.get() == "实盘"
        if live and not self.bn_live_ok_var.get():
            messagebox.showwarning("实盘未确认",
                                   "实盘下单需勾选「我确认实盘风险」", parent=self.root)
            return
        total = sum(x.quote for x in self.bn_plan)
        msg = (f"实盘真实下单：{len(self.bn_plan)} 笔，总额约 {total:.2f} USDT。\n"
               "请再次确认这是你想要的？" if live else
               f"将向测试网发送 {len(self.bn_plan)} 笔测试单（不会真实成交）。")
        if not messagebox.askyesno("确认执行", msg, parent=self.root):
            return

        try:
            c0 = self.bn_client or self._bn_client_from_ui()
        except Exception as e:
            messagebox.showerror("币安", str(e), parent=self.root)
            return

        def fn():
            c = c0
            if not c.can_sign:
                self._bn_queue.put(("status", "未配置 API Key，无法执行"))
                return
            binance_exec.validate_plan(c, self.bn_plan, live=live)
            if any(x.status != "可执行" for x in self.bn_plan):
                self._bn_queue.put(("plan", self.bn_plan))
                self._bn_queue.put(("status", "有不可执行项，已停止"))
                return
            results = binance_exec.execute_plan(c, self.bn_plan,
                                                live=live, allow_live=live)
            c.invalidate_cost_cache()
            self._bn_queue.put(("plan", self.bn_plan))
            ok = sum(1 for r in results if r.get("ok"))
            self._bn_queue.put(("status",
                                f"{'实盘' if live else '测试单'}完成: "
                                f"{ok}/{len(results)} 笔成功"))
        self._bn_run(fn)

    def _bn_cancel_all(self):
        if not messagebox.askyesno("撤销挂单",
                                   "撤销当前账户所有现货挂单？", parent=self.root):
            return

        try:
            c0 = self.bn_client or self._bn_client_from_ui()
        except Exception as e:
            messagebox.showerror("币安", str(e), parent=self.root)
            return

        def fn():
            c = c0
            orders = c.open_orders()
            syms = sorted({o.get("symbol") for o in orders if o.get("symbol")})
            done = 0
            for sym in syms:
                try:
                    c.cancel_open_orders(sym)
                    done += 1
                except Exception as e:
                    self._bn_queue.put(("log", f"撤销 {sym} 失败: {e}"))
            self._bn_queue.put(("status", f"已撤销 {done}/{len(syms)} 个交易对的挂单"))
        self._bn_run(fn)

    # ================ 7x24快讯 ================
    def _build_feed_tab(self):
        ctrl = ttk.Frame(self.tab_feed, padding=(8, 6))
        ctrl.pack(fill="x")
        ttk.Button(ctrl, text="刷新", command=self._feed_refresh).pack(side="left")
        self.feed_auto_var = tk.BooleanVar(value=True)
        ttk.Checkbutton(ctrl, text="自动刷新(60秒)", variable=self.feed_auto_var).pack(side="left", padx=8)
        ttk.Label(ctrl, text="  关键词过滤:").pack(side="left")
        self.feed_kw_var = tk.StringVar()
        ent = ttk.Entry(ctrl, textvariable=self.feed_kw_var, width=18)
        ent.pack(side="left", padx=4)
        ent.bind("<KeyRelease>", lambda e: self._render_feed())
        self.feed_status_var = tk.StringVar(value="加载中...")
        ttk.Label(ctrl, textvariable=self.feed_status_var, foreground=FG_MUTED).pack(side="right")

        tf = ttk.Frame(self.tab_feed, padding=(8, 4))
        tf.pack(fill="both", expand=True)
        cols = ("time", "impact", "text", "url")
        self.ftree = ttk.Treeview(tf, columns=cols, show="headings")
        for cname, h, w, a in (("time", "时间", 96, "center"), ("impact", "影响", 56, "center"),
                               ("text", "内容", 1020, "w")):
            self.ftree.heading(cname, text=h)
            self.ftree.column(cname, width=w, anchor=a)
        self.ftree.column("url", width=0, stretch=False)
        vsb = ttk.Scrollbar(tf, orient="vertical", command=self.ftree.yview)
        self.ftree.configure(yscrollcommand=vsb.set)
        self.ftree.pack(side="left", fill="both", expand=True)
        vsb.pack(side="right", fill="y")
        self.ftree.tag_configure("利好", foreground=COLOR_UP_DEFAULT)
        self.ftree.tag_configure("利空", foreground=COLOR_DOWN_DEFAULT)
        self.ftree.tag_configure("中性", foreground=COLOR_FLAT)
        self.ftree.bind("<Double-1>", lambda e: self._open_url_from_tree(self.ftree, 3))
        self.feed_rows = []
        self._feed_queue = queue.Queue()      # 工作线程只入队, 由主线程泵渲染(不跨线程碰 Tk)
        self._feed_refresh()
        self.root.after(300, self._feed_pump)
        self.root.after(60000, self._feed_tick)

    def _feed_tick(self):
        """每 60 秒心跳: 勾选自动刷新时才真正抓取。"""
        if not self._stop:
            if self.feed_auto_var.get():
                self._feed_refresh()
            self.root.after(60000, self._feed_tick)

    def _feed_refresh(self):
        def work():
            self._feed_queue.put(fetch_flash_news(50))
        threading.Thread(target=work, daemon=True).start()

    def _feed_pump(self):
        """主线程: 排空快讯队列并渲染。"""
        try:
            while True:
                rows = self._feed_queue.get_nowait()
                self.feed_rows = rows
                self._render_feed()
                if rows:
                    self.feed_status_var.set(
                        f"新浪7x24 · 最新 {rows[0]['time']} · 共 {len(rows)} 条 · 双击打开原文")
                else:
                    self.feed_status_var.set("快讯获取失败或为空")
        except queue.Empty:
            pass
        if not self._stop:
            self.root.after(300, self._feed_pump)

    def _render_feed(self):
        self.ftree.delete(*self.ftree.get_children())
        kw = (self.feed_kw_var.get() or "").strip().lower()
        shown = 0
        for i, r in enumerate(self.feed_rows):
            if kw and kw not in r["text"].lower():
                continue
            self.ftree.insert("", "end", iid=str(i),
                              values=(r["time"], r["impact"], r["text"], r["url"]),
                              tags=(r["impact"],))
            shown += 1
        if kw:
            self.feed_status_var.set(f"过滤「{kw}」: 命中 {shown} / {len(self.feed_rows)} 条")

    # ================ 问财选股 ================
    # 预设均为问财自然语言条件, 下拉选择后填入查询框, 点「查询」执行
    # (行业/概念两列是查询时自动附加的展示字段 _WENCAI_EXTRA_FIELDS, 不写进预设)
    WENCAI_PRESETS = (
        # 涨幅 / 量比 / 趋势
        "今日涨幅4%到5%，量比大于1.5，换手率大于3%",
        "昨日涨幅1%到4%，今日涨幅4%到5%，今日涨幅大于昨日涨幅",
        "连续上涨3天，换手率大于5%，非ST，市盈率小于50",
        "近5日涨幅大于10%，总市值小于100亿，非科创板，非北交所",
        # 换手率
        "换手率大于10%，量比大于2，今日涨幅大于3%，非ST",
        "换手率3%到8%，今日涨幅2%到5%，量比大于1.5，非ST",
        "连续3日换手率大于5%，今日涨幅大于3%，非ST",
        # 主力资金净流入
        "今日主力资金净流入大于5000万，换手率大于3%，非ST",
        "今日主力资金净流入大于5000万，今日涨幅小于0，非ST",       # 逆势吸筹(跌但主力净买)
        "近3日主力资金净流入大于1亿，非ST",
        "近5日主力资金净流入大于2亿，今日涨幅小于5%，非ST",
        # 主力资金净流出
        "今日主力资金净流出大于5000万，非ST",
        "近3日主力资金净流出大于1亿，非ST",
        "连续3日主力资金净流出，今日主力资金净流出大于3000万，非ST",
    )

    # 表头显示名(仅改显示文字; 内部列名仍用问财原名, 排序/取值/右键不受影响)
    _WENCAI_COL_LABEL = {"所属同花顺行业": "公司行业", "所属概念": "板块概念"}
    _WENCAI_TEXT_COLS = ("股票代码", "股票简称", "所属同花顺行业", "所属行业", "所属概念")
    # 列宽自适应: 按表头/单元格实测文字宽度算列宽并封顶; 超长文本用 … 截断(悬停看全文),
    # 某一列文字过长只截断自己, 不会把其他列挤宽或挤到屏幕外
    _WENCAI_COL_MIN = 64
    _WENCAI_COL_MAX = 230
    _WENCAI_LONG_COL_MAX = {"所属同花顺行业": 220, "所属行业": 200, "所属概念": 300}

    def _build_wencai_tab(self):
        top = ttk.Frame(self.tab_wencai, padding=(8, 6))
        top.pack(fill="x")
        ttk.Label(top, text="自然语言:").pack(side="left")
        self.wencai_query_var = tk.StringVar(value=self.wencai_last_query)
        ent = ttk.Entry(top, textvariable=self.wencai_query_var, width=56)
        ent.pack(side="left", padx=4)
        ent.bind("<Return>", lambda e: self._wencai_run())
        self.wencai_btn = ttk.Button(top, text="查询", command=self._wencai_run)
        self.wencai_btn.pack(side="left", padx=4)

        # 预设单独占一行: 条件描述较长, 下拉框撑满整行才能看全文字
        pre_row = ttk.Frame(self.tab_wencai, padding=(8, 0))
        pre_row.pack(fill="x")
        ttk.Label(pre_row, text="预设:").pack(side="left")
        cb = ttk.Combobox(pre_row, state="readonly", values=self.WENCAI_PRESETS,
                          height=min(len(self.WENCAI_PRESETS), 18))
        cb.pack(side="left", padx=4, fill="x", expand=True)
        cb.bind("<<ComboboxSelected>>", lambda e: self.wencai_query_var.set(cb.get()))
        self.wencai_status_var = tk.StringVar()

        top2 = ttk.Frame(self.tab_wencai, padding=(8, 0))
        top2.pack(fill="x")
        ttk.Label(top2, text="Cookie:").pack(side="left")
        self.wencai_cookie_var = tk.StringVar(value=self.wencai_cookie)
        ttk.Entry(top2, textvariable=self.wencai_cookie_var, width=66).pack(side="left", padx=4)
        ttk.Label(top2, text="浏览器打开 www.iwencai.com 登录后 → F12 → 控制台执行 copy(document.cookie) → 在 Cookie 框 Ctrl+V(仅存本地 wencai_cookie.local，不入库)",
                  foreground=FG_MUTED).pack(side="left", padx=4)

        # 状态/报错独占一行: 宽度随窗口变化自动换行, 长报错整段可见(不再被右边缘截断)
        st_row = ttk.Frame(self.tab_wencai, padding=(8, 2))
        st_row.pack(fill="x")
        self.wencai_status_lbl = ttk.Label(st_row, textvariable=self.wencai_status_var,
                                           foreground=FG_MUTED, anchor="w", justify="left")
        self.wencai_status_lbl.pack(side="left", fill="x", expand=True)
        self.wencai_status_lbl.bind("<Configure>", self._wencai_status_wrap)

        tf = ttk.Frame(self.tab_wencai, padding=(8, 4))
        tf.pack(fill="both", expand=True)
        self.wctree = ttk.Treeview(tf, columns=(), show="headings")
        vsb = ttk.Scrollbar(tf, orient="vertical", command=self.wctree.yview)
        hsb = ttk.Scrollbar(tf, orient="horizontal", command=self.wctree.xview)
        self.wctree.configure(yscrollcommand=vsb.set, xscrollcommand=hsb.set)
        self.wctree.grid(row=0, column=0, sticky="nsew")
        vsb.grid(row=0, column=1, sticky="ns")
        hsb.grid(row=1, column=0, sticky="ew")
        tf.rowconfigure(0, weight=1)
        tf.columnconfigure(0, weight=1)
        self.wctree.bind("<Double-1>", self._open_wencai_detail)
        self.wctree.bind("<Button-3>", self._on_wencai_right_click)
        self.wctree.bind("<Motion>", self._wencai_hover)
        self.wctree.bind("<Leave>", lambda e: self._wencai_hide_tip())
        self.wctree.bind("<Button-1>", lambda e: self._wencai_hide_tip(), add="+")

        # 文本宽度测量字体: 与主题里 Treeview 的字体一致(正文 9pt / 表头 9pt 粗体)
        try:
            self._wc_font = tkfont.Font(root=self.root, family="Microsoft YaHei", size=9)
            self._wc_font_h = tkfont.Font(root=self.root, family="Microsoft YaHei",
                                          size=9, weight="bold")
        except Exception:
            self._wc_font = self._wc_font_h = None
        self._wc_widths = {}
        self._wc_tip = None
        self._wc_tip_key = None

        self.wencai_cols = []
        self.wencai_rows = []
        self._wencai_busy = False
        self._wc_sort_col = None
        self._wc_sort_desc = True
        self._wencai_queue = queue.Queue()
        self._set_wencai_status("就绪 · 输入自然语言条件查询 (先在下方 Cookie 框粘贴浏览器登录 Cookie)")
        self.root.after(300, self._wencai_pump)

    def _wencai_status_wrap(self, event=None):
        """状态/报错标签随宽度自动换行, 保证长报错全文可见。"""
        try:
            w = int(getattr(event, "width", 0) or self.wencai_status_lbl.winfo_width()) - 4
            w = max(240, w)
            if getattr(self, "_wc_wrap_w", 0) != w:
                self._wc_wrap_w = w
                self.wencai_status_lbl.configure(wraplength=w)
        except Exception:
            pass

    def _set_wencai_status(self, text, error=False):
        """设置问财状态栏; error=True 用红色提示。"""
        self.wencai_status_var.set(text)
        try:
            self.wencai_status_lbl.configure(foreground="#F6465D" if error else FG_MUTED)
        except Exception:
            pass

    def _wencai_run(self):
        if self._wencai_busy:
            return
        query = (self.wencai_query_var.get() or "").strip()
        if not query:
            messagebox.showinfo("提示", "请输入自然语言条件, 如: 今日涨幅大于4%，量比大于1.5")
            return
        self.wencai_cookie = clean_wencai_cookie(self.wencai_cookie_var.get())
        self.wencai_cookie_var.set(self.wencai_cookie)
        self.wencai_last_query = query
        self._save_config()
        _prob = wencai_cookie_problem(self.wencai_cookie)
        if _prob:
            self._set_wencai_status(
                f"Cookie 有问题: {_prob} · 浏览器登录 www.iwencai.com → F12 → 控制台执行 "
                f"copy(document.cookie) → 在 Cookie 框 Ctrl+V 粘贴整串后再点「查询」", error=True)
            return
        self._wencai_busy = True
        self.wencai_btn.configure(state="disabled")
        self._set_wencai_status(f"查询中... (Cookie {len(self.wencai_cookie)} 字符, 请稍候)")

        def work():
            try:
                cols, rows = wencai_query(query, self.wencai_cookie)
                self._wencai_queue.put({"ok": True, "cols": cols, "rows": rows})
            except Exception as e:
                self._wencai_queue.put({"ok": False, "err": str(e)})
        threading.Thread(target=work, daemon=True).start()

    def _wencai_pump(self):
        """主线程: 排空问财查询结果并渲染(工作线程只入队)。"""
        try:
            while True:
                res = self._wencai_queue.get_nowait()
                self._wencai_busy = False
                self.wencai_btn.configure(state="normal")
                if res.get("ok"):
                    self._render_wencai(res["cols"], res["rows"])
                else:
                    _err = res.get("err", "查询失败")
                    _LOG.warning("问财查询失败: %s", _err)
                    self._set_wencai_status(_err, error=True)
        except queue.Empty:
            pass
        if not self._stop:
            self.root.after(300, self._wencai_pump)

    def _wc_text_w(self, text, heading=False):
        """实测文字像素宽度; 无字体对象时按中文字宽估算。"""
        f = self._wc_font_h if heading else self._wc_font
        if f is None:
            return int(sum(13 if ord(ch) > 127 else 7 for ch in str(text)))
        return int(f.measure(str(text)))

    def _wc_fit_text(self, text, width):
        """文本超过列宽 width(像素) 时截断并加 …; 完整内容在悬停浮窗里看。"""
        text = str(text)
        if self._wc_text_w(text) + 12 <= width:
            return text
        lo, hi = 0, len(text)
        while lo < hi:                      # 二分找能放下的最长前缀
            mid = (lo + hi + 1) // 2
            if self._wc_text_w(text[:mid] + "…") + 12 <= width:
                lo = mid
            else:
                hi = mid - 1
        return (text[:lo].rstrip() + "…") if lo > 0 else "…"

    def _wencai_hover(self, event):
        """鼠标停在被截断的单元格上 → 浮窗显示全文; 未截断的不弹。"""
        try:
            row = self.wctree.identify_row(event.y)
            col = self.wctree.identify_column(event.x)
            ci = int(col[1:]) - 1 if col.startswith("#") and col[1:].isdigit() else -1
        except Exception:
            return
        key, full = None, ""
        if row and 0 <= ci < len(self.wencai_cols):
            try:
                vals = self.wctree.item(row, "values") or ()
                shown = str(vals[ci]) if ci < len(vals) else ""
                if shown.endswith("…"):
                    ridx = self.wctree.index(row)
                    if 0 <= ridx < len(self.wencai_rows):
                        r = self.wencai_rows[ridx]
                        full = _wc_disp(r[ci]) if ci < len(r) else ""
                        if full:
                            key = (row, ci)
            except Exception:
                key, full = None, ""
        if key == self._wc_tip_key:
            return
        self._wencai_hide_tip()
        if key is not None:
            self._wc_tip_key = key
            self._wencai_show_tip(full, event.x_root, event.y_root)

    def _wencai_show_tip(self, text, x_root, y_root):
        try:
            tip = tk.Toplevel(self.root)
            tip.withdraw()
            tip.overrideredirect(True)
            tip.configure(bg=BORDER)
            lbl = tk.Label(tip, text=text[:600], bg=BG_CARD, fg=FG_TEXT,
                           font=("Microsoft YaHei", 9), justify="left",
                           wraplength=520, padx=8, pady=5)
            lbl.pack(padx=1, pady=1)
            tip.update_idletasks()
            px, py = x_root + 14, y_root + 20
            sw, sh = tip.winfo_screenwidth(), tip.winfo_screenheight()
            tw, th = tip.winfo_reqwidth(), tip.winfo_reqheight()
            px = max(0, min(px, sw - tw - 4))
            py = max(0, min(py, sh - th - 4))
            tip.geometry(f"+{px}+{py}")
            tip.deiconify()
            self._wc_tip = tip
        except Exception:
            self._wencai_hide_tip()

    def _wencai_hide_tip(self):
        t = getattr(self, "_wc_tip", None)
        self._wc_tip = None
        self._wc_tip_key = None
        if t is not None:
            try:
                t.destroy()
            except Exception:
                pass

    def _render_wencai(self, cols, rows):
        rows = rows[:300]
        self.wencai_cols, self.wencai_rows = cols, rows
        n = len(cols)
        disps = [[_wc_disp(v) for v in (list(r[:n]) + [""] * max(0, n - len(r)))] for r in rows]
        self._wencai_hide_tip()
        self.wctree.delete(*self.wctree.get_children())
        self.wctree.configure(columns=list(cols))
        # 列宽自适应: 取表头与可见单元格文字的最大实测宽度 + 内边距, 再按列封顶。
        # 超长文本(如概念列一大串)只在本列截断显示 …, 不会把其他列挤宽或挤到屏幕外
        for i, c in enumerate(cols):
            label = self._WENCAI_COL_LABEL.get(c, c)
            need = max(self._wc_text_w(label, True), self._wc_text_w(c, True)) + 20
            for d in disps:
                if d[i]:
                    m = self._wc_text_w(d[i]) + 20
                    if m > need:
                        need = m
            cap = max(self._WENCAI_LONG_COL_MAX.get(c, self._WENCAI_COL_MAX), self._WENCAI_COL_MIN)
            w = int(max(self._WENCAI_COL_MIN, min(need, cap)))
            self._wc_widths[c] = w
            self.wctree.heading(c, text=label, command=lambda col=c: self._sort_wencai(col))
            self.wctree.column(c, width=w, minwidth=self._WENCAI_COL_MIN, stretch=False,
                               anchor="w" if c in self._WENCAI_TEXT_COLS else "e")
        self._wencai_fill()
        cap_txt = " · 仅显示前300条" if len(rows) >= 300 else ""
        self._set_wencai_status(
            f"共 {len(rows)} 条{cap_txt} · {len(cols)}列(列宽按文字自适应, 过长显示…悬停看全文) · "
            f"表头排序 · 右键复制/查资讯 · 双击详情")

    def _wencai_fill(self):
        self._wencai_hide_tip()
        self.wctree.delete(*self.wctree.get_children())
        cols = self.wencai_cols
        n = len(cols)
        widths = [self._wc_widths.get(c, self._WENCAI_COL_MAX) for c in cols]
        for r in self.wencai_rows:
            vals = []
            for i in range(n):
                t = _wc_disp(r[i]) if i < len(r) else ""
                vals.append(self._wc_fit_text(t, widths[i]) if t else "")
            self.wctree.insert("", "end", values=vals)

    def _sort_wencai(self, col):
        if col not in self.wencai_cols:
            return
        if self._wc_sort_col == col:
            self._wc_sort_desc = not self._wc_sort_desc
        else:
            self._wc_sort_col = col
            self._wc_sort_desc = True
        i = self.wencai_cols.index(col)

        def kord(r):
            v = r[i] if i < len(r) else ""
            f = _wc_num(v)
            if f is not None:
                return (0, f)
            return (1, str(v))
        self.wencai_rows.sort(key=kord, reverse=self._wc_sort_desc)
        self._wencai_fill()

    def _wencai_selected_code(self, item):
        vals = self.wctree.item(item, "values")
        if not self.wencai_cols or "股票代码" not in self.wencai_cols:
            return ""
        return _wc_code_of(vals[self.wencai_cols.index("股票代码")])

    def _on_wencai_right_click(self, event):
        row = self.wctree.identify_row(event.y)
        if not row:
            return
        self.wctree.selection_set(row)
        code = self._wencai_selected_code(row)
        if code:
            self._show_context_menu(event, code)

    def _open_wencai_detail(self, _event):
        sel = self.wctree.selection()
        if not sel:
            return
        code = self._wencai_selected_code(sel[0])
        c = classify_symbol(code) if code else None
        if c:
            _t, disp, mkt = c
            webbrowser.open(detail_url(mkt, disp))

    def _screen_to_wencai(self):
        if getattr(self, "screen_market", "a") != "a":
            messagebox.showinfo("提示", "问财选股仅支持 A股；美股/ETF 请直接用本地筛选")
            return
        """把选股器当前条件翻译成问财自然语言查询, 并跳转到问财页。"""
        def f(var):
            try:
                return float(var.get())
            except (TypeError, ValueError):
                return None
        parts = []
        f_min, f_max = f(self.f_min_var), f(self.f_max_var)
        if f_min is not None and f_max is not None:
            parts.append(f"今日涨幅{min(f_min, f_max):g}%到{max(f_min, f_max):g}%")
        lb, hs = f(self.f_lb_var), f(self.f_hs_var)
        if lb is not None:
            parts.append(f"量比大于{lb:g}")
        if hs is not None:
            parts.append(f"换手率大于{hs:g}%")
        p_min, p_max = f(self.f_prev_min_var), f(self.f_prev_max_var)
        if p_min is not None and p_max is not None:
            parts.append(f"昨日涨幅{min(p_min, p_max):g}%到{max(p_min, p_max):g}%")
        elif p_min is not None:
            parts.append(f"昨日涨幅大于{p_min:g}%")
        elif p_max is not None:
            parts.append(f"昨日涨幅小于{p_max:g}%")
        st = f(self.f_streak_var)
        if st is not None:
            parts.append(f"连续上涨{int(st)}天")
        if self.f_accel_var.get():
            parts.append("今日涨幅大于昨日涨幅")
        if not parts:
            messagebox.showinfo("提示", "请先填写至少一个选股条件")
            return
        self.wencai_query_var.set("，".join(parts))
        self.nb.select(self.tab_wencai)
        self._set_wencai_status("已从选股器生成条件, 点「查询」执行 (需有效 cookie)")

    # ---------------- 关闭 ----------------
    def _on_close(self):
        self._stop = True
        self._factor_cancel.set()
        self._sync_factor_settings()
        self._save_config()
        _save_industry_cache()
        _save_concept_cache()
        _save_kline_cache()
        self.root.destroy()


def main():
    _load_industry_cache()
    _load_concept_cache()
    _load_kline_cache()
    root = tk.Tk()
    app = StockMonitorApp(root)
    app._poll()
    root.mainloop()


if __name__ == "__main__":
    main()
