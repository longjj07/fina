#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
零依赖多因子选股引擎 (Python 标准库)。

定位:
  幻方量化官网没有公开因子定义; 本模块采用其公开的方法论框架
  (全市场、数据驱动、横截面排序、AI/统计建模), 具体因子均为通用的公开量价因子,
  不代表幻方量化的专有因子, 也不构成任何投资建议。

流程:
  1) 取今日成交额前 N 的 A 股作为研究股票池;
  2) 抓取日K, 计算 100+ 个量价/流动性/形态/K线走势/技术指标/市场因子;
  3) 以「次日开盘买入、持有 h 日收盘卖出」为前瞻收益, 计算逐日横截面 RankIC;
  4) 按 ICIR、覆盖率、t 值、方向一致性筛选因子, 并剔除高相关因子;
  5) 前 70% 日期训练权重, 后 30% 日期做样本外检验;
  6) 用全样本权重给当前截面打分 (0~100), 输出明细与因子贡献。

用法:
  python factor_engine.py --selftest                 # 离线自检
  python factor_engine.py --limit 30 --lookback 120  # 联网小样本试跑
  python factor_engine.py --limit 300                # 全量研究
"""

import argparse
import bisect
import datetime
import gzip
import http.client
import json
import math
import os
import random
import socket
import sys
import threading
import time
import urllib.error
import urllib.request
import urllib.parse
from array import array
from collections import deque
from concurrent.futures import ThreadPoolExecutor, as_completed

try:
    import cache_db
except Exception:                       # 缓存层不可用时退回 JSON
    cache_db = None

UA = {"User-Agent": "Mozilla/5.0 (Windows NT 10.0; Win64; x64)"}
SINA_HDR = {"User-Agent": UA["User-Agent"], "Referer": "https://finance.sina.com.cn/"}
SINA_LIST_URL = ("https://vip.stock.finance.sina.com.cn/quotes_service/api/json_v2.php/"
                 "Market_Center.getHQNodeData?page={page}&num={num}&sort=amount&asc=0"
                 "&node={node}&symbol=")
KLINE_URL = "https://web.ifzq.gtimg.cn/appstock/app/fqkline/get?param={sym},day,,,{n},qfq"
# Binance 公有行情优先用 data-api.binance.vision (不限制地区, 无代理也能取),
# api.binance.com / api1-4 作为备用, 由 _http 的镜像切换自动尝试。
BINANCE_ALL_URL = "https://data-api.binance.vision/api/v3/ticker/24hr"
BINANCE_KLINES_URL = ("https://data-api.binance.vision/api/v3/klines?"
                      "symbol={sym}&interval=1d&limit={n}")
OKX_CANDLES_URL = "https://www.okx.com/api/v5/market/candles?instId={inst}&bar=1D&limit={n}"
OKX_TICKERS_URL = "https://www.okx.com/api/v5/market/tickers?instType=SPOT"
# 加密第三/第四备用源: Coinbase Exchange 公共行情(无地区限制) + CoinGecko 市值榜
COINBASE_API = "https://api.exchange.coinbase.com"
COINBASE_CANDLES_URL = COINBASE_API + "/products/{prod}/candles?granularity=86400"
COINGECKO_MARKETS_URL = ("https://api.coingecko.com/api/v3/coins/markets?vs_currency=usd"
                         "&order=market_cap_desc&per_page=100&page={page}"
                         "&price_change_percentage=24h")
NASDAQ_SCREENER_URL = ("https://api.nasdaq.com/api/screener/stocks?"
                       "tableonly=true&limit=25&offset=0&download=true")
# Yahoo 接口地址保留为可配置: 设置环境变量 FINA_YAHOO_BASE 可换成镜像/代理地址
YAHOO_BASE = os.environ.get("FINA_YAHOO_BASE",
                            "https://query1.finance.yahoo.com").rstrip("/")
# 美股数据源优先级: yahoo=Yahoo(默认) / em=东方财富(直连)
US_SOURCE = os.environ.get("FINA_US_SOURCE", "yahoo").strip().lower()
YAHOO_SCREENER_FIELDS = ",".join((
    "symbol", "longName", "shortName", "quoteType", "sector", "industry",
    "regularMarketPrice", "regularMarketChangePercent", "regularMarketChange",
    "regularMarketVolume", "regularMarketOpen", "regularMarketDayHigh",
    "regularMarketDayLow", "regularMarketPreviousClose", "regularMarketTime",
    "marketCap", "trailingPE", "priceToBook", "sharesOutstanding",
    "averageDailyVolume10Day", "fullExchangeName",
))
YAHOO_SCREENER_URL = (YAHOO_BASE + "/v1/finance/screener/predefined/saved"
                      "?scrIds=most_actives&count={count}&start={start}&fields="
                      + YAHOO_SCREENER_FIELDS)
NASDAQ_HIST_URL = ("https://api.nasdaq.com/api/quote/{sym}/historical?"
                   "assetclass=stocks&fromdate={fromdate}&limit={n}")
YAHOO_DAILY_URL = (YAHOO_BASE + "/v8/finance/chart/"
                   "{sym}?interval=1d&range={rng}")
# 东方财富美股(国内直连): 列表 / 日K / 指数
EM_US_LIST_URL = ("https://push2.eastmoney.com/api/qt/clist/get?"
                  "pn={page}&pz=100&po=1&np=1&fltt=2&invt=2&fid=f6"
                  "&fs=m:105,m:106,m:107"
                  "&fields=f2,f3,f5,f6,f8,f9,f10,f12,f13,f14,f15,f16,f17,"
                  "f18,f20,f23,f100")
EM_KLINE_URL = ("https://push2his.eastmoney.com/api/qt/stock/kline/get?"
                "secid={secid}&klt=101&fqt=1&lmt={n}&end=20500101"
                "&fields1=f1,f2,f3,f4,f5,f6&fields2=f51,f52,f53,f54,f55,f56")
EM_US_INDEX_SECIDS = ("100.SPX", "100.DJIA", "100.NDX")
# A股列表: 成交额排序, 带行业与总/流通市值(用于行业+规模中性化)
EM_A_LIST_URL = ("https://{host}/api/qt/clist/get?"
                 "pn={page}&pz=100&po=1&np=1&fltt=2&invt=2&fid=f6"
                 "&fs=m:0+t:6,m:0+t:80,m:1+t:2,m:1+t:23,m:0+t:81+s:2048"
                 "&fields=f12,f13,f14,f20,f21,f100")
EM_A_LIST_HOSTS = ("push2.eastmoney.com", "82.push2.eastmoney.com",
                   "7.push2.eastmoney.com", "10.push2.eastmoney.com",
                   "push2delay.eastmoney.com", "push2his.eastmoney.com")
# 东财 clist 全字段: 新浪列表不可用时的备用股票池(价格/涨跌/成交额/换手/市值)
EM_CLIST_URL = ("https://push2.eastmoney.com/api/qt/clist/get?"
                "pn={page}&pz=100&po=1&np=1&fltt=2&invt=2&fid=f6"
                "&fs={fs}&fields=f2,f3,f5,f6,f8,f12,f13,f14,f15,f16,f17,f18,f20,f21,f100")
EM_A_FS = "m:0+t:6,m:0+t:80,m:1+t:2,m:1+t:23,m:0+t:81+s:2048"
EM_ETF_FS = "b:MK0021,b:MK0022,b:MK0023,b:MK0024"


def _load_style_cache():
    try:
        with open(STYLE_CACHE_FILE, "r", encoding="utf-8") as f:
            data = json.load(f)
        if time.time() - float(data.get("_ts") or 0) < 7 * 86400:
            return data.get("map") or {}
    except Exception:
        pass
    return {}


def _save_style_cache(mapping):
    try:
        tmp = STYLE_CACHE_FILE + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump({"_ts": time.time(), "map": mapping}, f, ensure_ascii=False)
        os.replace(tmp, STYLE_CACHE_FILE)
    except Exception:
        pass


def fetch_a_style_map(limit=300):
    """A股 代码 -> {industry, cap}; 用于横截面行业/规模中性化。"""
    if not _src_ok("emlist"):
        return _load_style_cache()
    out = {}
    pages = max(1, (limit + 99) // 100)
    for page in range(1, pages + 1):
        try:
            data = _http_json(EM_A_LIST_URL.format(host="push2.eastmoney.com",
                                                   page=page), UA, timeout=12)
            rows = (data.get("data") or {}).get("diff") or []
        except Exception:
            rows = []
        if not rows:
            break
        for r in rows:
            code = str(r.get("f12") or "").strip()
            if not code:
                continue
            if int(r.get("f13") or 0) == 1:
                sym = "sh" + code
            elif code.startswith(("4", "8", "9")):
                sym = "bj" + code
            else:
                sym = "sz" + code
            ind = r.get("f100")
            cap = _to_float(r.get("f21")) or _to_float(r.get("f20"))
            out[sym] = {"industry": ind if ind not in (None, "-") else None,
                        "cap": cap}
        if len(out) >= limit:
            break
    with _SRC_LOCK:
        _SRC_STATE["emlist"] = ([0, 0.0] if out
                                else [2, time.time() + _SRC_TTL])
    if not out:
        return _load_style_cache()
    cached = _load_style_cache()
    cached.update(out)
    _save_style_cache(cached)
    return cached


# ---------------------------------------------------------------------------
# 资金流: 东财主力资金(大单+超大单净额), A股/ETF/港股/美股通用
# ---------------------------------------------------------------------------

_FLOW_CACHE = None
# 东财资金流熔断: 连续失败后暂停一段时间, 避免限流期间反复打爆接口
_FLOW_STATE = {"fails": 0, "off_until": 0.0}
_FLOW_BREAK_AFTER = 3
_FLOW_BREAK_SECONDS = 120.0
# 加密: Binance 日线主动买入占比 (taker buy / volume), 作为资金流代理
_CRYPTO_TAKER = {}


def _flow_mark_ok():
    _FLOW_STATE["fails"] = 0


def _flow_mark_fail():
    _FLOW_STATE["fails"] += 1
    if _FLOW_STATE["fails"] >= _FLOW_BREAK_AFTER:
        _FLOW_STATE["off_until"] = time.time() + _FLOW_BREAK_SECONDS


def _flow_open():
    return time.time() >= _FLOW_STATE["off_until"]


def _load_flow_cache():
    global _FLOW_CACHE
    if _FLOW_CACHE is not None:
        return _FLOW_CACHE
    cache = {}
    if cache_db is not None:
        for sym, ent in cache_db.load_all("flow").items():
            data = ent.get("data")
            if isinstance(data, dict) and data.get("rows"):
                cache[sym] = {"ts": ent.get("ts") or data.get("ts") or 0,
                              "rows": data["rows"]}
    if not cache:
        try:
            with open(FLOW_CACHE_FILE, "r", encoding="utf-8") as f:
                old = json.load(f)
            for sym, ent in (old or {}).items():
                if isinstance(ent, dict) and ent.get("rows"):
                    cache[sym] = ent
        except Exception:
            pass
    _FLOW_CACHE = cache
    return cache


def _save_flow_cache():
    """资金流已按 symbol 增量写入 SQLite; 这里只清理过期行。"""
    if cache_db is not None:
        cache_db.prune("flow", 7 * 86400)


def _us_flow_code(symbol):
    code = str(symbol)[2:].upper() if str(symbol).startswith("us") else ""
    for suf in (".OQ", ".N", ".A", ".O", ".PK", ".P"):
        if code.endswith(suf):
            code = code[:-len(suf)]
            break
    return code.replace("_", ".")


def _resolve_us_markets(codes):
    """用一次 ulist 请求同时试 105/106/107, 解析美股所属交易所。"""
    if not _flow_open():
        return
    todo = [c for c in codes
            if c and not _EM_US_MARKET.get(c)
            and not _EM_US_MARKET.get(c.replace(".", "_"))]
    if not todo:
        return
    secids = []
    for c in todo:
        base = c.replace(".", "_").replace("-", "_")
        secids.extend(f"{m}.{base}" for m in (105, 106, 107))
    for i in range(0, len(secids), 120):
        try:
            data = _http_json(EM_ULIST_URL.format(secids=",".join(secids[i:i + 120])),
                              UA, timeout=10)
            rows = (data.get("data") or {}).get("diff") or []
            _flow_mark_ok()
        except Exception:
            _flow_mark_fail()
            continue
        for r in rows:
            code = str(r.get("f12") or "").upper()
            mkt = r.get("f13")
            if code and mkt:
                _EM_US_MARKET[code] = int(mkt)
                _EM_US_MARKET[code.replace("_", ".")] = int(mkt)


def flow_secid(symbol):
    """symbol -> 东财 secid; 无法识别返回 None。"""
    sym = str(symbol or "")
    if sym.startswith("sh"):
        return "1." + sym[2:]
    if sym.startswith(("sz", "bj")):
        return "0." + sym[2:]
    if sym.startswith("hk"):
        return "116." + sym[2:]
    if sym.startswith("us"):
        code = _us_flow_code(sym)
        mkt = _EM_US_MARKET.get(code) or _EM_US_MARKET.get(code.replace(".", "_"))
        if not mkt:
            _resolve_us_markets([code])
            mkt = _EM_US_MARKET.get(code) or _EM_US_MARKET.get(code.replace(".", "_"))
        return f"{mkt}.{code.replace('.', '_')}" if mkt else None
    return None


def _parse_flow_rows(data):
    rows = []
    for line in (data or {}).get("klines") or []:
        p = str(line).split(",")
        if len(p) < 13:
            continue
        try:
            rows.append({
                "d": p[0],
                "main": float(p[1] or 0),
                "small": float(p[2] or 0),
                "medium": float(p[3] or 0),
                "large": float(p[4] or 0),
                "super": float(p[5] or 0),
                "main_pct": float(p[6] or 0),
                "super_pct": float(p[10] or 0),
                "close": float(p[11] or 0),
                "pct": float(p[12] or 0),
            })
        except (TypeError, ValueError):
            continue
    return rows


# 新浪资金流熔断(独立于东财): 连续失败后暂停 2 分钟
_SINA_FLOW_STATE = {"fails": 0, "off_until": 0.0}
_SINA_FLOW_BREAK_AFTER = 3
_SINA_FLOW_BREAK_SECONDS = 120.0


def _sina_flow_ok():
    return time.time() >= _SINA_FLOW_STATE["off_until"]


def _sina_flow_mark(ok):
    if ok:
        _SINA_FLOW_STATE["fails"] = 0
    else:
        _SINA_FLOW_STATE["fails"] += 1
        if _SINA_FLOW_STATE["fails"] >= _SINA_FLOW_BREAK_AFTER:
            _SINA_FLOW_STATE["off_until"] = time.time() + _SINA_FLOW_BREAK_SECONDS


def _a_flow_symbol(symbol):
    """新浪资金流仅覆盖 A股/ETF/北交所(sh/sz/bj + 6 位代码)。"""
    s = str(symbol or "").lower()
    return (len(s) == 8 and s[:2] in ("sh", "sz", "bj")
            and s[2:].isdigit())


def _parse_sina_flow_history(arr, n=140):
    """新浪资金流历史 -> 与东财同构的行。
    netamount=主力(超大+大单)净额, r0_net=超大单净额; ratioamount/r0_ratio 为小数比例。"""
    rows = []
    for r in arr if isinstance(arr, list) else []:
        if not isinstance(r, dict):
            continue
        dt = str(r.get("opendate") or "")[:10]
        if not dt:
            continue
        net = _to_float(r.get("netamount"), 0.0) or 0.0
        r0 = _to_float(r.get("r0_net"), 0.0) or 0.0
        trade = _to_float(r.get("trade"), 0.0) or 0.0
        chg = _to_float(r.get("changeratio"))
        ra = _to_float(r.get("ratioamount"))
        r0r = _to_float(r.get("r0_ratio"))
        rows.append({
            "d": dt,
            "main": net,
            "super": r0,
            "large": net - r0,
            "medium": 0.0,
            "small": 0.0,
            "main_pct": (ra * 100.0) if ra is not None else 0.0,
            "super_pct": (r0r * 100.0) if r0r is not None else 0.0,
            "close": trade,
            "pct": (chg * 100.0) if chg is not None else 0.0,
            "_fb": "sina",
        })
    rows.sort(key=lambda x: x["d"])
    return rows[-n:] if n else rows


def _fetch_sina_flow_history(symbol, n=140):
    """新浪资金流历史备用源(A/ETF/BJ); 失败/熔断返回 []。"""
    if not _a_flow_symbol(symbol) or not _sina_flow_ok():
        return []
    try:
        data = _http_json(SINA_FLOW_HIST_URL.format(sym=symbol, n=max(10, int(n))),
                          SINA_HDR, timeout=10)
    except Exception:
        _sina_flow_mark(False)
        return []
    rows = _parse_sina_flow_history(data, n)
    _sina_flow_mark(bool(rows))
    return rows


def _parse_sina_flow_rt(d):
    """新浪实时资金流 -> {main, pct}; amount 用 现价×成交量 估算。"""
    if not isinstance(d, dict):
        return None
    has_any = any(k in d for k in ("netamount", "r0_in", "r1_in", "r0_out"))
    if not has_any:
        return None
    trade = _to_float(d.get("trade"), 0.0) or 0.0
    vol = _to_float(d.get("volume"), 0.0) or 0.0
    net = _to_float(d.get("netamount"))
    r0 = ((_to_float(d.get("r0_in"), 0.0) or 0.0)
          - (_to_float(d.get("r0_out"), 0.0) or 0.0))
    r1 = ((_to_float(d.get("r1_in"), 0.0) or 0.0)
          - (_to_float(d.get("r1_out"), 0.0) or 0.0))
    main = net if net is not None else (r0 + r1)
    amount = trade * vol if trade > 0 and vol > 0 else 0.0
    pct = (main / amount * 100.0) if amount > 0 else None
    return {"main": float(main), "pct": pct, "_fb": "sina"}


def _fetch_sina_flow_snapshot_one(symbol):
    if not _a_flow_symbol(symbol) or not _sina_flow_ok():
        return None
    try:
        data = _http_json(SINA_FLOW_RT_URL.format(sym=symbol), SINA_HDR, timeout=8)
    except Exception:
        _sina_flow_mark(False)
        return None
    out = _parse_sina_flow_rt(data)
    _sina_flow_mark(bool(out))
    return out


def _cached_flow_last(symbol):
    """用本地缓存里最后一根资金流行兜底快照(网络源全不可用时)。"""
    hit = _load_flow_cache().get(symbol)
    rows = (hit or {}).get("rows") or []
    if not rows:
        return None
    last = rows[-1]
    main = _to_float(last.get("main"))
    pct = _to_float(last.get("main_pct"))
    if main is None and pct is None:
        return None
    return {"main": main, "pct": pct, "stale": True, "d": last.get("d")}


def fetch_flow_history(symbol, n=140, use_cache=True):
    """单只标的资金流日线(旧->新); 缓存 FLOW_CACHE_TTL 秒。
    东财主力资金(主, A/HK/US) -> 新浪资金流(A/ETF 备用) -> 本地旧缓存。"""
    cache = _load_flow_cache()
    hit = cache.get(symbol)
    if (use_cache and hit and hit.get("rows")
            and time.time() - float(hit.get("ts") or 0) < FLOW_CACHE_TTL):
        return hit["rows"]
    rows = []
    secid = flow_secid(symbol)
    if secid and _flow_open():
        try:
            data = _http_json(EM_FLOW_URL.format(secid=secid, n=n), UA, timeout=10)
            rows = _parse_flow_rows(data.get("data") or {})
            _flow_mark_ok() if rows else _flow_mark_fail()
        except Exception:
            _flow_mark_fail()
            rows = []
    if not rows:
        rows = _fetch_sina_flow_history(symbol, n)
    if rows:
        ts = time.time()
        cache[symbol] = {"ts": ts, "rows": rows}
        if cache_db is not None:
            cache_db.put("flow", symbol, {"ts": ts, "rows": rows}, ts=ts)
    elif hit and hit.get("rows"):
        return hit["rows"]
    return rows


def fetch_flow_histories(symbols, n=140, workers=8, use_cache=True,
                         progress_cb=None, cancel_event=None):
    """批量抓取资金流历史: {symbol: rows}。"""
    symbols = [s for s in symbols if s]
    out = {}
    if not symbols:
        return out
    us = sorted({_us_flow_code(s) for s in symbols if str(s).startswith("us")})
    if us:
        _resolve_us_markets(us)
    with ThreadPoolExecutor(max_workers=max(1, workers)) as ex:
        futs = {ex.submit(fetch_flow_history, s, n, use_cache): s for s in symbols}
        for i, fut in enumerate(as_completed(futs)):
            sym = futs[fut]
            try:
                out[sym] = fut.result()
            except Exception:
                out[sym] = []
            if progress_cb and (i % 10 == 0 or i + 1 == len(symbols)):
                _emit(progress_cb, "flow", i + 1, len(symbols),
                      f"资金流 {i + 1}/{len(symbols)}")
            _check(cancel_event)
    _save_flow_cache()
    return out


_LHB_MEM = {"ts": 0.0, "start": "", "by_symbol": {}}
_LHB_TTL = 1800.0


def _a_symbol(code):
    code = str(code or "").strip()
    if len(code) != 6 or not code.isdigit():
        return None
    if code.startswith("6"):
        return "sh" + code
    if code.startswith(("0", "3")):
        return "sz" + code
    if code.startswith(("4", "8", "92")):
        return "bj" + code
    if code.startswith("5"):
        return "sh" + code
    return "sz" + code


def fetch_lhb_history(days=200, use_cache=True):
    """龙虎榜机构专用席位历史: ({symbol: {date: {...}}}, 起始日)。

    days 为交易日近似值; 按日历日 *1.7 取起点。数据按日增量缓存到 SQLite。
    """
    global _LHB_MEM
    start = (datetime.date.today()
             - datetime.timedelta(days=int(max(30, days) * 1.7))).isoformat()
    now = time.time()
    if (use_cache and _LHB_MEM["by_symbol"]
            and now - _LHB_MEM["ts"] < _LHB_TTL
            and _LHB_MEM["start"] <= start):
        return _LHB_MEM["by_symbol"], _LHB_MEM["start"]
    flt = urllib.parse.quote(f"(TRADE_DATE>='{start}')")
    by_date = {}
    page, pages = 1, 1
    ok = False
    while page <= pages and page <= 40:
        try:
            data = (_http_json(LHB_URL.format(page=page, flt=flt),
                               UA, timeout=15).get("result") or {})
        except Exception:
            # 单个域失败时, 允许落到本地缓存(下面统一处理)
            break
        pages = int(data.get("pages") or 1)
        rows = data.get("data") or []
        if not rows and page == 1:
            ok = True                 # 区间内没有上榜记录也是有效结果
            break
        for r in rows:
            code = str(r.get("SECURITY_CODE") or "").strip()
            dt = str(r.get("TRADE_DATE") or "")[:10]
            if not code or not dt:
                continue
            net = _to_float(r.get("NET_BUY_AMT"), 0.0) or 0.0
            amt = _to_float(r.get("ACCUM_AMOUNT"), 0.0) or 0.0
            e = by_date.setdefault(dt, {}).setdefault(
                code, {"net": 0.0, "amount": 0.0,
                       "buy_n": 0, "sell_n": 0})
            # 同一股票/日可能有多条上榜原因; 取绝对值最大的净买, 避免重复累加
            if abs(net) > abs(e["net"]):
                e["net"] = net
            e["amount"] = max(e["amount"], amt)
            e["buy_n"] = max(e["buy_n"],
                             int(_to_float(r.get("BUY_TIMES"), 0) or 0))
            e["sell_n"] = max(e["sell_n"],
                              int(_to_float(r.get("SELL_TIMES"), 0) or 0))
        if page >= pages:
            ok = True
            break
        page += 1
    if not ok:
        # 拉取失败: 用缓存里区间内的数据
        by_date = {}
        if cache_db is not None:
            for dt, ent in cache_db.load_all("lhb").items():
                if start <= dt:
                    by_date[dt] = ent.get("data") or {}
        if not by_date:
            if _LHB_MEM.get("by_symbol"):
                return _LHB_MEM["by_symbol"], _LHB_MEM["start"]
            return {}, start
    else:
        if cache_db is not None:
            cache_db.put_many("lhb", by_date)
            cache_db.prune("lhb", 400 * 86400)
    by_symbol = {}
    for dt, m in by_date.items():
        for code, e in m.items():
            sym = _a_symbol(code)
            if sym:
                by_symbol.setdefault(sym, {})[dt] = e
    _LHB_MEM = {"ts": now, "start": start, "by_symbol": by_symbol}
    return by_symbol, start


def lhb_rows_for(by_symbol, symbol):
    m = by_symbol.get(symbol) or {}
    return [{"d": d, **e} for d, e in sorted(m.items())]


def lhb_snapshot(days=20):
    """最近 N 个交易日机构龙虎榜汇总: {symbol: {net, days}}。"""
    by_symbol, _start = fetch_lhb_history(days=max(60, days * 3))
    all_dates = sorted({d for m in by_symbol.values() for d in m})[-days:]
    window = set(all_dates)
    out = {}
    for sym, m in by_symbol.items():
        ds = [d for d in m if d in window]
        if not ds:
            continue
        out[sym] = {"net": sum(m[d]["net"] for d in ds), "days": len(ds)}
    return out


_VAL_MEM = {}
_VAL_SNAP_MEM = {}
_VAL_TTL = 6 * 3600.0
_VAL_SNAP_TTL = 1800.0


def _val_code(symbol):
    s = str(symbol or "")
    if s[:2] in ("sh", "sz", "bj"):
        return s[2:]
    digits = "".join(ch for ch in s if ch.isdigit())
    return digits[-6:] if len(digits) >= 6 else s


def _val_snapshot_from_em(symbol):
    """东财 push2 个股快照 -> PE_TTM/PB/流通市值; 失败返回 None。"""
    secid = flow_secid(symbol)
    if not secid:
        return None
    try:
        data = _http_json(EM_QUOTE_GET_URL.format(secid=secid, fields=EM_VAL_FIELDS),
                          UA, timeout=8)
    except Exception:
        return None
    d = (data or {}).get("data") if isinstance(data, dict) else None
    if not isinstance(d, dict):
        return None
    pe = _to_float(d.get("f162"))
    pb = _to_float(d.get("f167"))
    price = _to_float(d.get("f43"))
    cap = _to_float(d.get("f117")) or _to_float(d.get("f116"))
    pe = pe if pe and pe > 0 else None
    pb = pb if pb and pb > 0 else None
    if pe is None and pb is None:
        return None
    return {"pe": pe, "pb": pb, "ps": None, "cap": cap, "price": price}


def _val_snapshot_from_tencent(symbol):
    """腾讯行情估值字段兜底: PE p[52]/p[39], PB p[46](A)/p[58](HK)/p[51](US), 市值 p[44]/p[45](亿)。"""
    if not str(symbol).startswith(("sh", "sz", "bj", "hk", "us")):
        return None
    try:
        raw = _http("https://qt.gtimg.cn/q=" + symbol, UA, timeout=6).decode("gbk", "replace")
        p = raw.split('"')[1].split("~")
    except Exception:
        return None
    if len(p) < 47:
        return None
    price = _to_float(p[3])
    pe = _to_float(p[52]) if len(p) > 52 else None
    if pe is None:
        pe = _to_float(p[39])
    if symbol.startswith("hk"):
        pb = _to_float(p[58]) if len(p) > 58 else None
    elif symbol.startswith("us"):
        pb = _to_float(p[51]) if len(p) > 51 else None
    else:
        pb = _to_float(p[46])
    cap_yi = _to_float(p[44]) or _to_float(p[45])
    cap = cap_yi * 1e8 if cap_yi else None
    pe = pe if pe and pe > 0 else None
    pb = pb if pb and pb > 0 else None
    if pe is None and pb is None:
        return None
    return {"pe": pe, "pb": pb, "ps": None, "cap": cap, "price": price}


def _val_snapshot_row(symbol, code):
    """估值单点快照兜底(东财 push2 -> 腾讯行情), 带 _snap 标记;
    compute_symbol_factors 会用日K收盘价把它展开为日频序列(PE/PB×收盘价比例)。"""
    now = time.time()
    hit = _VAL_SNAP_MEM.get(code)
    if hit and now - hit[0] < _VAL_SNAP_TTL:
        return hit[1]
    snap = _val_snapshot_from_em(symbol) or _val_snapshot_from_tencent(symbol)
    if not snap:
        return []
    rows = [{"d": "", "pe": snap["pe"], "pb": snap["pb"], "ps": None,
             "cap": snap["cap"], "_snap": True, "_price": snap["price"]}]
    _VAL_SNAP_MEM[code] = (now, rows)
    return rows


def fetch_valuation_history(symbol, use_cache=True):
    """东财每日估值: [{d, pe, pb, ps, cap}] 旧->新; 按 symbol 缓存。
    数据中心不可用/无数据时: 本地旧缓存 -> 东财 push2 快照 -> 腾讯行情快照(带 _snap)。"""
    code = _val_code(symbol)
    if not code:
        return []
    hit = _VAL_MEM.get(code)
    if use_cache and hit and time.time() - hit["ts"] < _VAL_TTL:
        return hit["rows"]
    if use_cache and cache_db is not None:
        ent = cache_db.get("valuation", code)
        if ent and time.time() - float(ent.get("ts") or 0) < _VAL_TTL:
            rows = (ent.get("data") or {}).get("rows") or []
            if rows:
                _VAL_MEM[code] = {"ts": ent["ts"], "rows": rows}
                return rows
    rows = []
    flt = urllib.parse.quote(f'(SECURITY_CODE="{code}")')
    try:
        data = ((_http_json(VAL_URL.format(flt=flt), UA, timeout=12)
                 .get("result") or {}).get("data") or [])
        for r in data:
            dt = str(r.get("TRADE_DATE") or "")[:10]
            if not dt:
                continue
            rows.append({"d": dt,
                         "pe": _to_float(r.get("PE_TTM")),
                         "pb": _to_float(r.get("PB_MRQ")),
                         "ps": _to_float(r.get("PS_TTM")),
                         "cap": _to_float(r.get("NOTLIMITED_MARKETCAP_A"))})
        rows.sort(key=lambda x: x["d"])
    except Exception:
        rows = []
    if rows:
        ts = time.time()
        _VAL_MEM[code] = {"ts": ts, "rows": rows}
        if cache_db is not None:
            cache_db.put("valuation", code, {"ts": ts, "rows": rows}, ts=ts)
        return rows
    # 数据中心失败/空数据: 先返回内存/磁盘旧数据, 没有旧数据再用估值快照兜底
    if hit and hit.get("rows"):
        return hit["rows"]
    if cache_db is not None:
        try:
            ent = cache_db.get("valuation", code)
        except Exception:
            ent = None
        stale = ((ent or {}).get("data") or {}).get("rows") or []
        if stale:
            return stale
    sym = str(symbol or "")
    if sym[:2] not in ("sh", "sz", "bj", "hk", "us"):
        sym = _a_symbol(code) or sym
    return _val_snapshot_row(sym, code)


def fetch_valuations(symbols, workers=8, use_cache=True,
                     progress_cb=None, cancel_event=None):
    syms = [s for s in symbols if s]
    out = {}
    if not syms:
        return out
    with ThreadPoolExecutor(max_workers=max(1, workers)) as ex:
        futs = {ex.submit(fetch_valuation_history, s, use_cache): s
                for s in syms}
        for i, fut in enumerate(as_completed(futs)):
            sym = futs[fut]
            try:
                out[sym] = fut.result()
            except Exception:
                out[sym] = []
            if progress_cb and (i % 20 == 0 or i + 1 == len(syms)):
                _emit(progress_cb, "value", i + 1, len(syms),
                      f"估值 {i + 1}/{len(syms)}")
            _check(cancel_event)
    return out


def fetch_flow_snapshot(symbols, chunk=50):
    """批量实时主力净额/净占比: {symbol: {main, pct}}。
    主源东财 ulist 批量; 缺失的 A股用新浪实时资金流补齐; 仍缺失用本地资金流日线最后一行。"""
    symbols = [s for s in symbols if s]
    if not symbols:
        return {}
    out = {}
    if _flow_open():
        us = sorted({_us_flow_code(s) for s in symbols if str(s).startswith("us")})
        if us:
            _resolve_us_markets(us)
        sec_map = {}
        for s in symbols:
            sid = flow_secid(s)
            if sid:
                sec_map[s] = sid
        ids = list(sec_map.values())
        for i in range(0, len(ids), chunk):
            try:
                data = _http_json(EM_ULIST_URL.format(secids=",".join(ids[i:i + chunk])),
                                  UA, timeout=8)
                rows = (data.get("data") or {}).get("diff") or []
                _flow_mark_ok()
            except Exception:
                _flow_mark_fail()
                continue
            by_code = {}
            for r in rows:
                code = str(r.get("f12") or "").upper()
                if code:
                    by_code[code] = r
                    by_code[code.replace("_", ".")] = r
            for sym, sid in sec_map.items():
                code = sid.split(".", 1)[1].upper()
                r = by_code.get(code) or by_code.get(code.replace("_", "."))
                if r:
                    main = _to_float(r.get("f62"))
                    if main is not None:
                        out[sym] = {"main": main, "pct": _to_float(r.get("f184"))}
    # 东财不可用/缺失: A股/ETF 用新浪实时资金流补齐(每只单独请求, 小并发)
    missing_a = [s for s in symbols if s not in out and _a_flow_symbol(s)]
    if missing_a and _sina_flow_ok():
        with ThreadPoolExecutor(max_workers=min(8, len(missing_a))) as ex:
            futs = {ex.submit(_fetch_sina_flow_snapshot_one, s): s for s in missing_a}
            for fut in as_completed(futs):
                try:
                    q = fut.result()
                except Exception:
                    q = None
                if q:
                    out[futs[fut]] = q
    # 仍缺失(港股/美股或无缓存): 用本地资金流历史最后一根兜底
    for s in symbols:
        if s not in out:
            last = _cached_flow_last(s)
            if last:
                out[s] = last
    return out
US_FALLBACK = [
    "AAPL", "MSFT", "NVDA", "GOOGL", "AMZN", "META", "TSLA", "AVGO", "AMD",
    "NFLX", "JPM", "V", "MA", "COST", "HD", "UNH", "XOM", "JNJ", "WMT", "PG",
    "LLY", "ORCL", "CRM", "ADBE", "CSCO", "INTC", "QCOM", "TXN", "MU", "AMAT",
    "BAC", "WFC", "GS", "MS", "C", "BLK", "SPGI", "CAT", "DE", "GE",
]
CRYPTO_STABLE = {
    "USDC", "FDUSD", "TUSD", "DAI", "USDP", "BUSD", "EUR", "AEUR", "USDD",
    "PYUSD", "USD1", "XAUT", "PAXG", "RLUSD",
}
KLINE_HDR = {"User-Agent": UA["User-Agent"], "Referer": "https://gu.qq.com/"}
SINA_KLINE_URL = ("https://money.finance.sina.com.cn/quotes_service/api/json_v2.php/"
                  "CN_MarketData.getKLineData?symbol={sym}&scale=240&ma=no&datalen={n}")
INDEX_SYMBOL = "sh000300"
CACHE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "factor_cache.json")
INDUSTRY_CACHE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                   "industry_cache.json")
STYLE_CACHE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                                "style_cache.json")
FLOW_CACHE_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                               "flow_cache.json")
FLOW_CACHE_TTL = 1800.0
FLOW_UT = "b2884a393a59ad64002292a3e90d46a5"
# 东财资金流日线: 日期,主力,小单,中单,大单,超大单,主力%,小单%,中单%,大单%,超大单%,收盘,涨幅
EM_FLOW_URL = ("https://push2his.eastmoney.com/api/qt/stock/fflow/daykline/get?"
               "secid={secid}&klt=101&lmt={n}&fields1=f1,f2,f3,f7"
               "&fields2=f51,f52,f53,f54,f55,f56,f57,f58,f59,f60,f61,f62,f63,f64,f65"
               "&ut=" + FLOW_UT)
# 批量快照: 一次请求可取 A股/港股/美股的 主力净额(f62) 与净占比(f184)
EM_ULIST_URL = ("https://push2.eastmoney.com/api/qt/ulist.np/get?fltt=2&invt=2"
                "&fields=f12,f13,f14,f62,f184&secids={secids}")
# 新浪资金流(A股/ETF/北交所): 东财资金流不可用时的备用源
# 历史: [{opendate, trade, changeratio, netamount, ratioamount, r0_net, r0_ratio, ...}]
SINA_FLOW_HIST_URL = ("https://money.finance.sina.com.cn/quotes_service/api/json_v2.php/"
                      "MoneyFlow.ssl_qsfx_zjlrqs?page=1&num={n}&sort=opendate&asc=0"
                      "&daima={sym}")
# 实时: {r0_in, r0_out, r1_in, r1_out, netamount, trade, volume, changeratio, ...}
SINA_FLOW_RT_URL = ("https://money.finance.sina.com.cn/quotes_service/api/json_v2.php/"
                    "MoneyFlow.ssi_ssfx_flzjtj?daima={sym}")
# 东财个股快照(push2 域名组, 与 datacenter-web 不同源): 估值/行业兜底
EM_QUOTE_GET_URL = ("https://push2.eastmoney.com/api/qt/stock/get?fltt=2&invt=2"
                    "&secid={secid}&fields={fields}")
EM_VAL_FIELDS = "f43,f57,f58,f60,f116,f117,f127,f162,f167,f168"
# 龙虎榜机构专用席位买卖(按日批量): NET_BUY_AMT / ACCUM_AMOUNT
LHB_URL = ("https://datacenter-web.eastmoney.com/api/data/v1/get?"
           "reportName=RPT_ORGANIZATION_TRADE_DETAILS"
           "&columns=SECURITY_CODE,SECURITY_NAME_ABBR,TRADE_DATE,NET_BUY_AMT,"
           "BUY_AMT,SELL_AMT,BUY_TIMES,SELL_TIMES,ACCUM_AMOUNT"
           "&pageSize=500&pageNumber={page}&sortColumns=TRADE_DATE&sortTypes=-1"
           "&filter={flt}")
# 每日估值: PE_TTM / PB_MRQ / PS_TTM / 流通市值
VAL_URL = ("https://datacenter-web.eastmoney.com/api/data/v1/get?"
           "reportName=RPT_VALUEANALYSIS_DET"
           "&columns=SECURITY_CODE,TRADE_DATE,PE_TTM,PB_MRQ,PS_TTM,"
           "NOTLIMITED_MARKETCAP_A"
           "&pageSize=500&pageNumber=1&sortColumns=TRADE_DATE&sortTypes=-1"
           "&filter={flt}")
CACHE_VERSION = 1
CACHE_TTL = 1800.0
MISS_TTL = 600.0
TRADING_DAYS = 252
NAN = float("nan")


class Cancelled(Exception):
    pass


# 类别 key -> 中文名
CATEGORIES = (
    ("momentum", "动量"),
    ("trend", "趋势"),
    ("volatility", "波动"),
    ("liquidity", "流动性"),
    ("flow", "资金流"),
    ("value", "估值"),
    ("pattern", "形态"),
    ("market", "市场"),
    ("indicator", "技术指标"),
)
CATEGORY_LABEL = dict(CATEGORIES)

# key -> (显示名, 类别 key, 定义)
FACTOR_DEFS = {
    "ret_1": ("1日收益", "momentum", "C_t/C_{t-1}-1"),
    "ret_5": ("5日收益", "momentum", "C_t/C_{t-5}-1"),
    "ret_10": ("10日收益", "momentum", "C_t/C_{t-10}-1"),
    "ret_20": ("20日收益", "momentum", "C_t/C_{t-20}-1"),
    "ret_60": ("60日收益", "momentum", "C_t/C_{t-60}-1"),
    "mom_5_1": ("5日动量(剔除1日)", "momentum", "C_{t-1}/C_{t-6}-1"),
    "mom_10_1": ("10日动量(剔除1日)", "momentum", "C_{t-1}/C_{t-11}-1"),
    "mom_20_1": ("20日动量(剔除1日)", "momentum", "C_{t-1}/C_{t-21}-1"),
    "ma_dev_5": ("偏离MA5", "trend", "C_t/MA5-1"),
    "ma_dev_10": ("偏离MA10", "trend", "C_t/MA10-1"),
    "ma_dev_20": ("偏离MA20", "trend", "C_t/MA20-1"),
    "ma_dev_60": ("偏离MA60", "trend", "C_t/MA60-1"),
    "slope_20": ("20日趋势斜率", "trend", "log(close) 对时间 OLS 斜率"),
    "rsi_14": ("RSI14", "trend", "(RSI-50)/50"),
    "macd_hist": ("MACD柱", "trend", "(DIF-DEA)/close"),
    "max_ret_20": ("20日最大单日涨幅", "momentum", "max(日收益, 20日)"),
    "risk_adj_mom_20": ("风险调整动量20日", "momentum", "(C_t/C_{t-20}-1)/(std(log收益,20)×√20)"),
    "risk_adj_mom_60": ("风险调整动量60日", "momentum", "(C_t/C_{t-60}-1)/(std(log收益,60)×√60)"),
    "realvol_5": ("5日已实现波动", "volatility", "std(log收益,5)*sqrt(252)"),
    "realvol_20": ("20日已实现波动", "volatility", "std(log收益,20)*sqrt(252)"),
    "realvol_60": ("60日已实现波动", "volatility", "std(log收益,60)*sqrt(252)"),
    "downvol_20": ("20日下行波动", "volatility", "sqrt(mean(min(r,0)^2))*sqrt(252)"),
    "atr_14": ("ATR14/价格", "volatility", "ATR14/close"),
    "mdd_60": ("60日最大回撤", "volatility", "min(C/cummax-1)"),
    "range_20": ("20日振幅", "volatility", "(max(high)-min(low))/close"),
    "skew_20": ("20日收益偏度", "volatility", "日收益三阶矩"),
    "kurt_20": ("20日收益峰度", "volatility", "日收益四阶矩"),
    "autocorr_20": ("收益自相关", "volatility", "lag1 自相关(20日)"),
    "idio_vol_60": ("60日特质波动", "volatility", "realvol60×√(1-corr60²)"),
    "volratio_5": ("5日/20日量比", "liquidity", "mean(V,5)/mean(V,20)"),
    "vol_trend_20": ("20日量能趋势", "liquidity", "log(volume) 对时间 OLS 斜率"),
    "vol_cv_20": ("20日量能变异", "liquidity", "std(V,20)/mean(V,20)"),
    "amihud_20": ("Amihud非流动性", "liquidity", "mean(|r|/(close*volume))"),
    "pv_corr_20": ("量价相关性", "liquidity", "corr(收益, log量变化)"),
    "obv_slope_20": ("OBV斜率", "liquidity", "20日OBV变化/平均量"),
    "vol_surge_1": ("当日量能突增", "liquidity", "V_t/前19日均量-1"),
    "obv_slope_5": ("5日OBV斜率", "liquidity", "(OBV_t-OBV_{t-5})/(MA5(V)×5)"),
    "mfi_14": ("MFI14", "liquidity", "(MFI-50)/50"),
    "close_pos_5": ("5日收盘位置", "pattern", "mean((C-L)/(H-L))"),
    "close_pos_20": ("20日收盘位置", "pattern", "mean((C-L)/(H-L))"),
    "upper_shadow_20": ("20日上影线", "pattern", "mean((H-max(O,C))/C)"),
    "lower_shadow_20": ("20日下影线", "pattern", "mean((min(O,C)-L)/C)"),
    "pos_day_ratio_20": ("20日上涨天数占比", "pattern", "mean(ret>0)"),
    "gap_20": ("20日跳空幅度", "pattern", "mean((O_t-C_{t-1})/C_{t-1})"),
    # ---- K线形态与走势结构(收盘位置/实体/影线/通道/量价配合) ----
    "cmf_20": ("资金流量CMF20", "pattern", "Σ(V×((C-L)-(H-C))/(H-L),20)/ΣV"),
    "vwap_dev_20": ("VWAP偏离20日", "pattern", "C_t/VWAP20-1"),
    "amt_up_ratio_20": ("上涨日量占比20日", "pattern", "Σ(V|上涨,20)/Σ(V,20)-0.5"),
    "kline_body_20": ("阳线实体占比20日", "pattern", "mean((C-O)/(H-L),20)"),
    "intraday_ret_5": ("5日日内收益", "pattern", "Σlog(C/O,5)"),
    "intraday_ret_20": ("20日日内收益", "pattern", "Σlog(C/O,20)"),
    "upper_shadow_5": ("5日上影线", "pattern", "mean((H-max(O,C))/C,5)"),
    "lower_shadow_5": ("5日下影线", "pattern", "mean((min(O,C)-L)/C,5)"),
    "donchian_pos_20": ("唐奇安通道位置", "pattern", "(C-min(L,20))/(max(H,20)-min(L,20))-0.5"),
    "high_60_prox": ("距60日高点", "pattern", "C_t/max(H,60)-1"),
    "breakout_20": ("20日高点突破", "pattern", "C_t/max(H_{t-20..t-1})-1"),
    "vw_ret_20": ("量加权收益20日", "pattern", "Σ(r×V,20)/Σ(V,20)"),
    "beta_60": ("60日Beta", "market", "cov(r, index)/var(index)"),
    "corr_60": ("60日指数相关", "market", "corr(r, index)"),
    "resid_mom_20": ("20日残差动量", "market", "ret20 - beta*index_ret20"),
    # ---- 技术指标(含金叉/死叉等信号) ----
    "macd_dif": ("MACD DIF", "indicator", "DIF/close"),
    "macd_hist_chg": ("MACD柱变化", "indicator", "当日柱体变化/close"),
    "macd_state": ("MACD多空", "indicator", "DIF>DEA ? +1 : -1"),
    "macd_fresh": ("MACD信号新鲜度", "indicator", "方向×距上次交叉天数衰减"),
    "kdj_k": ("KDJ-K", "indicator", "(K-50)/50"),
    "kdj_d": ("KDJ-D", "indicator", "(D-50)/50"),
    "kdj_j": ("KDJ-J", "indicator", "(J-50)/50"),
    "kdj_state": ("KDJ多空", "indicator", "K>D ? +1 : -1"),
    "kdj_fresh": ("KDJ信号新鲜度", "indicator", "方向×距上次交叉天数衰减"),
    "boll_pos": ("布林带位置", "indicator", "(C-mid)/(上轨-下轨)"),
    "boll_break": ("布林突破", "indicator", "上轨 +1 / 下轨 -1 / 其余 0"),
    "wr_14": ("威廉%R14", "indicator", "(50-WR)/50"),
    "cci_20": ("CCI20", "indicator", "CCI/100"),
    "adx_14": ("ADX14", "indicator", "ADX/100"),
    "di_diff_14": ("DI差14", "indicator", "(+DI - -DI)/100"),
    "trix_12": ("TRIX12", "indicator", "三重EMA变化率×100"),
    "psy_12": ("心理线PSY12", "indicator", "12日上涨占比-0.5"),
    "bias_6": ("乖离率BIAS6", "indicator", "C/MA6-1"),
    "rsi_6": ("RSI6", "indicator", "(RSI6-50)/50"),
    "ma_cross_5_20": ("MA5/MA20", "indicator", "MA5/MA20-1"),
    "ma_cross_10_60": ("MA10/MA60", "indicator", "MA10/MA60-1"),
    "ma_state_5_20": ("均线多空", "indicator", "MA5>MA20 ? +1 : -1"),
    "ma_fresh": ("均线信号新鲜度", "indicator", "方向×距上次交叉天数衰减"),
    "vol_ma_cross": ("量均线5/20", "indicator", "MA5(V)/MA20(V)-1"),
    "vol_fresh": ("量能信号新鲜度", "indicator", "方向×距上次交叉天数衰减"),
    "boll_bw_20": ("布林带宽", "indicator", "(上轨-下轨)/中轨"),
    "boll_bw_chg_20": ("布林带宽变化20日", "indicator", "带宽_t/带宽_{t-20}-1"),
    "aroon_osc_25": ("Aroon振荡器25", "indicator", "(AroonUp-AroonDown)/100"),
    "rsi14_slope_5": ("RSI14五日变化", "indicator", "(RSI14_t-RSI14_{t-5})/50"),
    "adx_slope_5": ("ADX五日变化", "indicator", "(ADX_t-ADX_{t-5})/100"),
    "ma_align": ("均线多头排列", "indicator", "[(MA5>MA10)+(MA10>MA20)+(MA20>MA60)-1.5]/1.5"),
    "ma20_slope_5": ("MA20五日斜率", "indicator", "MA20_t/MA20_{t-5}-1"),
    "trend_lin_20": ("趋势线性度20日", "indicator", "corr(logC, 时间, 20)"),
    "macd_hist_slope_5": ("MACD柱五日变化", "indicator", "Δ(DIF-DEA)(5日)/close"),
    # 资金流(东财主力资金: 大单+超大单净额; A股/ETF/港股/美股通用)
    "flow_main_1": ("主力净占比1日", "flow", "主力净流入/成交额"),
    "flow_main_5": ("主力净占比5日", "flow", "5日主力净占比均值"),
    "flow_main_20": ("主力净占比20日", "flow", "20日主力净占比均值"),
    "flow_super_5": ("超大单净占比5日", "flow", "5日超大单净占比均值"),
    "flow_persist_10": ("主力流入持续性", "flow", "10日主力净流入为正天数占比-0.5"),
    "flow_accel": ("主力资金加速", "flow", "3日均值-10日均值"),
    "flow_divergence": ("资金价格背离", "flow", "5日主力净占比×(5日跌?+1:-1)"),
    "flow_corr_20": ("资金收益相关", "flow", "20日主力净额与日收益相关系数"),
    "lhb_net_20": ("机构龙虎榜净买20日", "flow", "20日机构席位净买入/成交额"),
    "lhb_days_20": ("机构龙虎榜上榜20日", "flow", "20日上榜天数/20"),
    # 估值(A股, 东财每日估值)
    "ep_ttm": ("盈利收益率EP", "value", "1/PE_TTM"),
    "bp_mrq": ("账面市值比BP", "value", "1/PB_MRQ"),
    "sp_ttm": ("营收市值比SP", "value", "1/PS_TTM"),
    "ep_chg_20": ("EP变化20日", "value", "EP较20日前变化"),
    "pb_pct_120": ("PB历史分位", "value", "PB在近120日分位-0.5"),
}
FACTOR_KEYS = tuple(FACTOR_DEFS)

# 因子金融逻辑先验: key -> (预期方向, 一句话逻辑)
# 方向只作为"质检/降权"参考, 统计证据足够强时仍可保留(标注逻辑冲突)
_CATEGORY_PRIOR = {
    "momentum": (1, "动量效应：近期相对强势倾向延续"),
    "trend": (1, "趋势跟随：价格相对均线走强视为趋势延续"),
    "volatility": (-1, "低波动异象：波动越低，风险调整后收益更稳"),
    "liquidity": (0, "量能/流动性：方向依赖市场环境，不设先验"),
    "flow": (1, "资金流：主力/超大单净流入代表大资金吸筹"),
    "value": (1, "估值：低估值/高盈利收益率长期占优"),
    "pattern": (1, "形态强度：收盘位置高、上涨天数多代表承接强"),
    "market": (0, "市场暴露：Beta/相关性方向随行情切换"),
    "indicator": (0, "技术指标：交叉/超买超卖方向随周期变化"),
}
FACTOR_PRIOR = {k: _CATEGORY_PRIOR.get(v[1], (0, ""))
                for k, v in FACTOR_DEFS.items()}
FACTOR_PRIOR.update({
    "rsi_14": (0, "RSI：强动量与超买回落相互抵消，不设先验"),
    "mfi_14": (0, "资金流指标：方向依赖周期，不设先验"),
    "skew_20": (-1, "彩票偏好：高偏度股票未来收益偏低"),
    "kurt_20": (0, "峰度：极端波动方向不稳定"),
    "autocorr_20": (0, "收益自相关：动量延续与短线反转相互抵消，方向随周期变化"),
    "mdd_60": (1, "60日最大回撤为负值, 回撤越浅(数值越高)代表走势越稳"),
    "max_ret_20": (-1, "彩票效应：20日最大单日涨幅过高代表投机情绪，未来收益偏低"),
    "upper_shadow_20": (-1, "上影线长代表上方抛压"),
    "lower_shadow_20": (1, "下影线长代表下方承接"),
    "gap_20": (0, "跳空：方向依赖消息与情绪"),
    "beta_60": (-1, "低Beta异象：高Beta在弱市回撤更大"),
    "corr_60": (0, "指数相关性：无稳定方向"),
    "resid_mom_20": (1, "残差动量：剔除市场后的个股动量"),
    "amihud_20": (0, "非流动性：短期方向不稳定"),
    "volratio_5": (1, "放量代表资金关注度提升"),
    "vol_trend_20": (1, "量能趋势上行代表资金持续流入"),
    "vol_cv_20": (0, "量能波动：方向不稳定"),
    "obv_slope_20": (1, "OBV上行代表量价配合"),
    "macd_dif": (1, "MACD在零轴上方代表中期趋势偏多"),
    "macd_hist_chg": (1, "柱体扩张代表动能增强"),
    "macd_state": (1, "DIF在DEA上方为多头结构"),
    "macd_fresh": (1, "刚发生金叉的趋势更新鲜"),
    "kdj_state": (1, "K在D上方为短线多头"),
    "kdj_fresh": (1, "刚金叉的短线动能更强"),
    "boll_break": (1, "突破上轨代表强势"),
    "boll_pos": (0, "布林位置：强势与超买相互抵消"),
    "ma_state_5_20": (1, "短均线在长均线上方为多头排列"),
    "ma_fresh": (1, "刚金叉的均线信号更新鲜"),
    "ma_cross_5_20": (1, "短均线相对长均线走强"),
    "ma_cross_10_60": (1, "中期均线相对长期走强"),
    "vol_fresh": (1, "量能刚金叉代表资金短期回流"),
    "vol_ma_cross": (1, "短期量能高于中期量能"),
    "bias_6": (-1, "乖离率过高代表短期超买，易回落"),
    "trix_12": (1, "平滑趋势上行"),
    "adx_14": (0, "趋势强度：不区分方向"),
    "di_diff_14": (1, "+DI高于-DI代表多头占优"),
    "psy_12": (0, "心理线：情绪方向不稳定"),
    "cci_20": (0, "CCI：强势与超买相互抵消"),
    "wr_14": (0, "威廉指标：超买超卖方向依赖周期"),
    "close_pos_5": (1, "收盘靠近当日高点代表尾盘强势"),
    "close_pos_20": (1, "20日收盘位置高代表承接强"),
    "pos_day_ratio_20": (1, "上涨天数多代表趋势延续"),
    "flow_main_1": (1, "当日主力资金净流入代表大单吸筹"),
    "flow_main_5": (1, "5日主力资金持续净流入"),
    "flow_main_20": (1, "20日主力资金持续净流入"),
    "flow_super_5": (1, "超大单净流入代表机构级资金"),
    "flow_persist_10": (1, "资金流入天数占比高代表持续吸筹"),
    "flow_accel": (1, "资金流入加速代表增量资金进场"),
    "flow_divergence": (1, "资金流入而价格未涨, 视为吸筹背离"),
    "flow_corr_20": (0, "资金与收益相关性: 既可能推动也可能追随, 不设先验"),
    "lhb_net_20": (1, "机构专用席位龙虎榜净买入代表机构资金进场"),
    "lhb_days_20": (1, "机构上榜天数多代表资金持续关注"),
    "ep_ttm": (1, "盈利收益率高(低PE)的股票长期收益更好"),
    "bp_mrq": (1, "账面市值比高(低PB)的价值效应"),
    "sp_ttm": (1, "营收市值比高(低PS)的价值效应"),
    "ep_chg_20": (1, "盈利收益率改善代表估值消化或盈利上修"),
    "pb_pct_120": (-1, "PB处于历史高位代表估值偏贵, 未来收益偏低"),
    "risk_adj_mom_20": (1, "风险调整后的相对强势比原始涨幅更稳定"),
    "risk_adj_mom_60": (1, "中期风险调整动量常优于原始动量"),
    "idio_vol_60": (-1, "特质波动异象：高特质波动股票未来收益偏低"),
    "vol_surge_1": (0, "单日放量既是资金进场也可能是情绪高潮，方向依赖所处位置"),
    "obv_slope_5": (1, "短期OBV上行代表量价配合"),
    "cmf_20": (1, "资金流量指标为正代表收盘偏强且有成交量确认"),
    "vwap_dev_20": (0, "站上VWAP代表买盘主导，但偏离过大也可能超买回落，不设先验"),
    "amt_up_ratio_20": (1, "放量日多为上涨日代表量价健康"),
    "kline_body_20": (1, "阳线实体占比高代表多头控盘"),
    "intraday_ret_5": (0, "日内收益方向不稳定：尾盘拉升既有承接也有诱多"),
    "intraday_ret_20": (0, "日内收益方向不稳定"),
    "upper_shadow_5": (-1, "短周期上影线长代表抛压"),
    "lower_shadow_5": (1, "短周期下影线长代表承接"),
    "donchian_pos_20": (1, "通道位置高代表处于短期强势区"),
    "high_60_prox": (0, "距高点远近：强势股接近高点，但追高也有回落风险"),
    "breakout_20": (1, "突破20日高点代表强势延续"),
    "vw_ret_20": (0, "量加权收益：放量上涨与放量下跌相互抵消，方向依赖周期"),
    "boll_bw_20": (0, "带宽代表波动水平，方向不稳定"),
    "boll_bw_chg_20": (0, "带宽变化：波动放大可能向上也可能向下"),
    "aroon_osc_25": (1, "Aroon振荡器为正代表近期高点比低点更新"),
    "rsi14_slope_5": (1, "RSI上行代表动能改善"),
    "adx_slope_5": (0, "趋势强度变化不区分方向"),
    "ma_align": (1, "均线多头排列代表趋势结构完整"),
    "ma20_slope_5": (1, "中期均线上行代表趋势向上"),
    "trend_lin_20": (1, "价格沿直线稳定上行代表趋势健康"),
    "macd_hist_slope_5": (1, "MACD柱持续放大代表动能增强"),
})


def _logic_status(key, st):
    prior, _thesis = FACTOR_PRIOR.get(key, (0, ""))
    ic = st.get("ew_mean_ic")
    if ic is None:
        ic = st.get("mean_ic")
    if not prior or ic is None:
        return "无先验"
    return "一致" if (ic > 0) == (prior > 0) else "冲突"


# ---------------------------------------------------------------------------
# 基础工具
# ---------------------------------------------------------------------------

_PROXY_CHECK = {"ts": 0.0, "alive": None}
_DIRECT_OPENER = None


def _proxy_usable():
    """系统代理存在但进程未运行时返回 False, 改用直连。"""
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


def _maybe_gunzip(data):
    """部分接口(如东财 F10)即使未声明 Accept-Encoding 也会返回 gzip。"""
    if data[:2] == b"\x1f\x8b":
        try:
            return gzip.decompress(data)
        except Exception:
            return data
    return data


# ---------------------------------------------------------------------------
# 数据源备用域名: 某个域名在另一台电脑上解析失败/被墙/被限流时自动切换。
# 同一个接口组内地址路径一致, 所以可以只替换 host 后重试。
# ---------------------------------------------------------------------------
def _build_host_aliases():
    table = {}

    def add_group(hosts):
        for h in hosts:
            cur = list(table.get(h, ()))
            for x in hosts:
                if x != h and x not in cur:
                    cur.append(x)
            table[h] = tuple(cur)

    # 东财历史K线/资金流: push2his 及数字镜像, 最后再退到普通 push2
    his = ("push2his.eastmoney.com", "1.push2his.eastmoney.com",
           "2.push2his.eastmoney.com", "3.push2his.eastmoney.com",
           "7.push2his.eastmoney.com", "10.push2his.eastmoney.com",
           "82.push2his.eastmoney.com", "push2.eastmoney.com",
           "82.push2.eastmoney.com", "push2delay.eastmoney.com")
    add_group(his)
    # 东财实时/列表行情: push2 数字镜像(push2his 也能响应 ulist/clist)
    push = ("push2.eastmoney.com", "82.push2.eastmoney.com",
            "7.push2.eastmoney.com", "10.push2.eastmoney.com",
            "push2delay.eastmoney.com", "push2his.eastmoney.com")
    add_group(push)
    # 东财 F10 / 数据中心
    add_group(("emweb.securities.eastmoney.com", "emweb.eastmoney.com"))
    add_group(("datacenter-web.eastmoney.com", "datacenter.eastmoney.com"))
    # 新浪财经(vip / money 两套域名都可用)
    add_group(("vip.stock.finance.sina.com.cn", "money.finance.sina.com.cn"))
    # 腾讯日K(proxy.finance.qq.com/ifzqgtimg 由 _expand_alias_urls 另行拼接)
    add_group(("web.ifzq.gtimg.cn", "ifzq.gtimg.cn"))
    # 腾讯行情
    add_group(("qt.gtimg.cn", "sqt.gtimg.cn", "web.sqt.gtimg.cn"))
    # Binance 公有行情: data-api.binance.vision 无地区限制, 作为主/备切换
    add_group(("data-api.binance.vision", "api.binance.com", "api1.binance.com",
               "api2.binance.com", "api3.binance.com", "api4.binance.com"))
    # OKX
    add_group(("www.okx.com", "aws.okx.com"))
    # Yahoo: 主域名 + query2 镜像 + FINA_YAHOO_BASE 自定义地址
    yh = []
    custom = (urllib.parse.urlsplit(YAHOO_BASE).hostname or "").lower()
    for h in (custom, "query1.finance.yahoo.com", "query2.finance.yahoo.com"):
        if h and h not in yh:
            yh.append(h)
    add_group(tuple(yh))
    return table


_HOST_ALIASES = _build_host_aliases()
_HOST_DOWN_LOCK = threading.Lock()
_HOST_DOWN_UNTIL = {}
_HOST_DOWN_SECONDS = 60.0


def _expand_alias_urls(url):
    """主地址在前, 备用镜像在后; 腾讯行情代理使用不同路径前缀。"""
    try:
        parts = urllib.parse.urlsplit(url)
    except Exception:
        return [url]
    host = (parts.hostname or "").lower()
    if not host:
        return [url]
    out = [url]
    seen = {url}
    for alt in _HOST_ALIASES.get(host, ()):
        u = urllib.parse.urlunsplit((parts.scheme, alt, parts.path,
                                     parts.query, parts.fragment))
        if u not in seen:
            seen.add(u)
            out.append(u)
    if host in ("web.ifzq.gtimg.cn", "ifzq.gtimg.cn"):
        u = urllib.parse.urlunsplit(("https", "proxy.finance.qq.com",
                                     "/ifzqgtimg" + parts.path,
                                     parts.query, parts.fragment))
        if u not in seen:
            out.append(u)
    return out


def _host_available(host, now):
    with _HOST_DOWN_LOCK:
        return _HOST_DOWN_UNTIL.get(host, 0.0) <= now


def _host_mark(host, ok):
    if host not in _HOST_ALIASES and host != "proxy.finance.qq.com":
        return
    with _HOST_DOWN_LOCK:
        if ok:
            _HOST_DOWN_UNTIL.pop(host, None)
        else:
            _HOST_DOWN_UNTIL[host] = time.time() + _HOST_DOWN_SECONDS


_TLS = threading.local()


def _keepalive_get(url, headers, timeout=10):
    """线程本地 HTTPS 长连接 GET; 任何异常由调用方回退 urllib。"""
    u = urllib.parse.urlsplit(url)
    if u.scheme != "https" or not u.hostname:
        raise ValueError("keepalive only for https")
    key = (u.hostname, u.port or 443)
    pool = getattr(_TLS, "pool", None)
    if pool is None:
        pool = {}
        _TLS.pool = pool
    conn = pool.get(key)
    if conn is None:
        conn = http.client.HTTPSConnection(u.hostname, u.port or 443,
                                           timeout=timeout)
        pool[key] = conn
    path = (u.path or "/") + (("?" + u.query) if u.query else "")
    try:
        conn.request("GET", path, headers=headers or {})
        resp = conn.getresponse()
        data = resp.read()
        status, reason, rh, will_close = resp.status, resp.reason, resp.headers, resp.will_close
    except Exception:
        try:
            conn.close()
        except Exception:
            pass
        pool.pop(key, None)
        raise
    if will_close:
        try:
            conn.close()
        except Exception:
            pass
        pool.pop(key, None)
    if status >= 300:
        raise urllib.error.HTTPError(url, status, reason, rh, None)
    return _maybe_gunzip(data)


def _http_one(url, headers, timeout):
    global _DIRECT_OPENER
    req = urllib.request.Request(url, headers=headers)
    if _is_domestic(url) or not _proxy_usable():
        # 国内直连: 优先复用 TLS 连接, 失败再回退 urllib
        try:
            return _keepalive_get(url, headers, timeout)
        except urllib.error.HTTPError:
            raise
        except Exception:
            pass
        if _DIRECT_OPENER is None:
            _DIRECT_OPENER = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with _DIRECT_OPENER.open(req, timeout=timeout) as resp:
            return resp.read()
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        return resp.read()


def _ordered_urls(url):
    urls = _expand_alias_urls(url)
    if len(urls) <= 1:
        return urls
    now = time.time()
    alive = [u for u in urls if _host_available(
        (urllib.parse.urlsplit(u).hostname or "").lower(), now)]
    # 全部处于冷却时只探测原地址, 避免离线环境下每次请求逐个超时
    return alive if alive else [urls[0]]


def _http(url, headers, timeout=10):
    """GET 并自动在主/备用域名间切换; 返回解压后的字节。"""
    ordered = _ordered_urls(url)
    started = time.time()
    budget = timeout * 2.0 + 2.0 if len(ordered) > 1 else timeout + 2.0
    last_err = None
    for i, u in enumerate(ordered):
        if i > 0 and time.time() - started > budget:
            break
        host = (urllib.parse.urlsplit(u).hostname or "").lower()
        try:
            data = _http_one(u, headers, timeout)
        except Exception as e:
            last_err = e
            _host_mark(host, False)
            continue
        _host_mark(host, True)
        return _maybe_gunzip(data)
    raise last_err if last_err is not None else RuntimeError("http failed")


def _http_json(url, headers, timeout=10):
    """GET 并按 JSON 解析; 返回非 JSON(例如被劫持的 HTML 页)时切换备用域名。"""
    ordered = _ordered_urls(url)
    started = time.time()
    budget = timeout * 2.0 + 2.0 if len(ordered) > 1 else timeout + 2.0
    last_err = None
    for i, u in enumerate(ordered):
        if i > 0 and time.time() - started > budget:
            break
        host = (urllib.parse.urlsplit(u).hostname or "").lower()
        try:
            raw = _maybe_gunzip(_http_one(u, headers, timeout))
            data = json.loads(raw.decode("utf-8-sig", "replace"))
        except Exception as e:
            last_err = e
            _host_mark(host, False)
            continue
        _host_mark(host, True)
        return data
    raise last_err if last_err is not None else RuntimeError("http json failed")


def _to_float(x, default=None):
    try:
        v = float(x)
        return v if math.isfinite(v) else default
    except (TypeError, ValueError):
        return default


def _mean(xs):
    vals = [x for x in xs if x is not None and math.isfinite(x)]
    return sum(vals) / len(vals) if vals else None


def _std(xs, ddof=1):
    vals = [x for x in xs if x is not None and math.isfinite(x)]
    n = len(vals)
    if n <= ddof:
        return None
    m = sum(vals) / n
    return math.sqrt(sum((x - m) ** 2 for x in vals) / (n - ddof))


def _hac_t(vals, lag=None):
    """IC 序列的 Newey-West HAC t 值, 修正日度 IC 的自相关。"""
    xs = [x for x in vals if x is not None and math.isfinite(x)]
    n = len(xs)
    if n < 6:
        return None
    mean = sum(xs) / n
    e = [x - mean for x in xs]
    g0 = sum(x * x for x in e) / n
    if g0 <= 0:
        return None
    L = max(1, min(5, n // 10)) if lag is None else max(0, int(lag))
    s = g0
    for k in range(1, min(L, n - 1) + 1):
        gk = sum(e[i] * e[i - k] for i in range(k, n)) / n
        s += 2.0 * (1.0 - k / float(L + 1)) * gk
    var = s / n
    return mean / math.sqrt(var) if var > 0 else None


def _pearson(xs, ys):
    if len(xs) != len(ys):
        n = min(len(xs), len(ys))
        xs, ys = xs[:n], ys[:n]
    pairs = [(x, y) for x, y in zip(xs, ys)
             if x is not None and y is not None and math.isfinite(x) and math.isfinite(y)]
    n = len(pairs)
    if n < 5:
        return None
    mx = sum(x for x, _ in pairs) / n
    my = sum(y for _, y in pairs) / n
    sxx = sum((x - mx) ** 2 for x, _ in pairs)
    syy = sum((y - my) ** 2 for _, y in pairs)
    if sxx <= 0 or syy <= 0:
        return None
    sxy = sum((x - mx) * (y - my) for x, y in pairs)
    return sxy / math.sqrt(sxx * syy)


def _mdd(closes):
    peak = -float("inf")
    worst = 0.0
    for c in closes:
        if c is None or c <= 0:
            continue
        peak = max(peak, c)
        if peak > 0:
            worst = min(worst, c / peak - 1.0)
    return worst if peak > -float("inf") else None


def _rankdata(vals):
    pairs = [(i, v) for i, v in enumerate(vals) if v is not None and math.isfinite(v)]
    out = [None] * len(vals)
    m = len(pairs)
    if not m:
        return out
    pairs.sort(key=lambda t: t[1])
    j = 0
    while j < m:
        k = j
        while k < m and pairs[k][1] == pairs[j][1]:
            k += 1
        avg = (j + k - 1) / 2.0
        for idx, _ in pairs[j:k]:
            out[idx] = avg
        j = k
    return out


def _percentile_rank(vals):
    ranks = _rankdata(vals)
    m = sum(1 for r in ranks if r is not None)
    if m <= 1:
        return [0.5 if r is not None else None for r in ranks]
    return [r / (m - 1.0) if r is not None else None for r in ranks]


def _spearman(xs, ys):
    pairs = [(x, y) for x, y in zip(xs, ys)
             if x is not None and y is not None and math.isfinite(x) and math.isfinite(y)]
    if len(pairs) < 10:
        return None
    rx = _rankdata([x for x, _ in pairs])
    ry = _rankdata([y for _, y in pairs])
    return _pearson(rx, ry)


def _rank_ic_at(arr, fwd, off, S, min_names):
    """两个已排名数组的 Pearson 相关(=Spearman IC); 返回 (ic, pairs)。"""
    n = 0
    sx = sy = sxx = syy = sxy = 0.0
    for si in range(S):
        x = arr[off + si]
        y = fwd[si]
        if math.isfinite(x) and math.isfinite(y):
            n += 1
            sx += x
            sy += y
            sxx += x * x
            syy += y * y
            sxy += x * y
    if n < min_names:
        return None, n
    cov = sxy - sx * sy / n
    vx = sxx - sx * sx / n
    vy = syy - sy * sy / n
    if vx <= 0 or vy <= 0:
        return None, n
    return cov / math.sqrt(vx * vy), n


def _bj_now():
    t = time.gmtime(time.time() + 8 * 3600)
    return time.strftime("%Y-%m-%d", t), t.tm_hour * 60 + t.tm_min


def _check(cancel_event):
    if cancel_event is not None and cancel_event.is_set():
        raise Cancelled()


def _emit(progress_cb, stage, done, total, msg):
    if progress_cb is None:
        return
    try:
        progress_cb(stage, done, total, msg)
    except Exception:
        pass


# ---------------------------------------------------------------------------
# 数据抓取与缓存
# ---------------------------------------------------------------------------

def _fetch_em_universe(limit=300, exclude_st=True, node="hs_a", market="a"):
    """新浪列表不可用时的备用股票池: 东财 clist(多镜像自动切换)。"""
    fs = EM_ETF_FS if node == "etf_hq_fund" else EM_A_FS
    out = []
    seen = set()
    page = 1
    max_page = max(2, int(limit / 100) + 3)
    while len(out) < limit and page <= max_page:
        try:
            data = _http_json(EM_CLIST_URL.format(page=page, fs=fs),
                              UA, timeout=12)
        except Exception:
            break
        rows = (data.get("data") or {}).get("diff") or []
        if not rows:
            break
        for r in rows:
            code = str(r.get("f12") or "").strip()
            if not code:
                continue
            sym = _a_symbol(code)
            if not sym or sym in seen:
                continue
            name = str(r.get("f14") or "")
            if exclude_st and ("ST" in name.upper() or "退" in name):
                continue
            if node == "etf_hq_fund" and any(
                    k in name for k in ("货币", "日利", "短融", "现金", "债", "添益",
                                       "理财", "保证金", "快线", "国开", "政金")):
                continue
            price = _to_float(r.get("f2"))
            amount = _to_float(r.get("f6"))
            if price is None or price <= 0 or amount is None or amount <= 0:
                continue
            seen.add(sym)
            vol = _to_float(r.get("f5"), 0) or 0
            out.append({
                "symbol": sym,
                "code": code,
                "name": name,
                "price": price,
                "pct": _to_float(r.get("f3")),
                "amount": amount,
                "turnover": _to_float(r.get("f8")),
                "high": _to_float(r.get("f15")),
                "low": _to_float(r.get("f16")),
                "open": _to_float(r.get("f17")),
                "volume": vol * 100.0,          # 东财为手, 统一成股
                "mktcap": (_to_float(r.get("f20"), 0) or 0) / 1e4,   # 万元
                "float_cap": (_to_float(r.get("f21"), 0) or 0) / 1e4,
                "market": market,
            })
            if len(out) >= limit:
                break
        if len(rows) < 100:
            break
        page += 1
    return out


def fetch_sina_universe(limit=300, exclude_st=True, node="hs_a", market="a"):
    """成交额降序的 A 股/ETF 池; 新浪主机不可用时自动切换东财列表。"""
    out = []
    seen = set()
    page = 1
    max_page = max(2, int(limit / 100) + 3)
    while len(out) < limit and page <= max_page:
        url = SINA_LIST_URL.format(page=page, num=100, node=node)
        try:
            arr = _http_json(url, SINA_HDR, timeout=12)
        except Exception:
            break
        if not arr:
            break
        for r in arr:
            sym = str(r.get("symbol") or "")
            if not sym.startswith(("sh", "sz", "bj")) or sym in seen:
                continue
            name = str(r.get("name") or "")
            if exclude_st and ("ST" in name.upper() or "退" in name):
                continue
            if node == "etf_hq_fund" and any(
                    k in name for k in ("货币", "日利", "短融", "现金", "债", "添益",
                                       "理财", "保证金", "快线", "国开", "政金")):
                continue
            price = _to_float(r.get("trade"))
            amount = _to_float(r.get("amount"))
            if price is None or price <= 0 or amount is None or amount <= 0:
                continue
            seen.add(sym)
            out.append({
                "symbol": sym,
                "code": str(r.get("code") or sym[2:]),
                "name": name,
                "price": price,
                "pct": _to_float(r.get("changepercent")),
                "amount": amount,
                "turnover": _to_float(r.get("turnoverratio")),
                "high": _to_float(r.get("high")),
                "low": _to_float(r.get("low")),
                "open": _to_float(r.get("open")),
                "volume": _to_float(r.get("volume")),
                "mktcap": _to_float(r.get("mktcap")),
                "float_cap": _to_float(r.get("nmc")),
                "market": market,
            })
            if len(out) >= limit:
                break
        page += 1
    if not out:
        out = _fetch_em_universe(limit, exclude_st=exclude_st,
                                 node=node, market=market)
    return out


def _parse_bars(arr, today_str, before_close):
    out = []
    for b in arr:
        if not isinstance(b, (list, tuple)) or len(b) < 6:
            continue
        date = str(b[0])[:10]
        try:
            o, c, h, l, v = (float(b[1]), float(b[2]), float(b[3]),
                             float(b[4]), float(b[5]))
        except (TypeError, ValueError):
            continue
        if not all(math.isfinite(x) for x in (o, c, h, l, v)):
            continue
        if c <= 0 or h < l or v < 0:
            continue
        out.append((date, o, c, h, l, v))
    ded = {}
    for row in out:
        if row[0] <= today_str:
            ded[row[0]] = row
    rows = sorted(ded.values(), key=lambda x: x[0])
    # 当日盘中未定型 bar 不参与因子/训练
    if rows and rows[-1][0] == today_str and before_close:
        rows = rows[:-1]
    return rows


def _fetch_tencent_bars(symbol, n):
    try:
        data = _http_json(KLINE_URL.format(sym=symbol, n=n),
                          KLINE_HDR, timeout=10)
        node = (data.get("data") or {}).get(symbol) or {}
        arr = node.get("qfqday") or node.get("day") or []
        today, minutes = _bj_now()
        return _parse_bars(arr, today, minutes < 15 * 60 + 10)
    except Exception:
        return []


def _fetch_sina_bars(symbol, n):
    """腾讯限流时的回退源。新浪日K为不复权价, 成交量按股/100 统一成手。"""
    try:
        arr = _http_json(SINA_KLINE_URL.format(sym=symbol, n=n),
                         SINA_HDR, timeout=10)
        if not isinstance(arr, list):
            return []
        rows = []
        for x in arr:
            if not isinstance(x, dict):
                continue
            o = _to_float(x.get("open"))
            c = _to_float(x.get("close"))
            h = _to_float(x.get("high"))
            l = _to_float(x.get("low"))
            v = _to_float(x.get("volume"))
            date = str(x.get("day") or "")[:10]
            if None in (o, c, h, l, v) or not date:
                continue
            rows.append((date, o, c, h, l, v / 100.0))
        today, minutes = _bj_now()
        return _parse_bars(rows, today, minutes < 15 * 60 + 10)
    except Exception:
        return []


def _fetch_em_a_bars(symbol, n):
    """A股/ETF 日K 的第三备用源: 东财 push2his(前复权)。"""
    try:
        data = _http_json(EM_KLINE_URL.format(secid=flow_secid(symbol),
                                              n=max(10, int(n))), UA, timeout=12)
        rows = []
        for line in (data.get("data") or {}).get("klines") or []:
            p = str(line).split(",")
            if len(p) < 6:
                continue
            try:
                rows.append((p[0][:10], float(p[1]), float(p[2]),
                             float(p[3]), float(p[4]), float(p[5])))
            except (TypeError, ValueError):
                continue
        today, minutes = _bj_now()
        return _parse_bars(rows, today, minutes < 15 * 60 + 10)
    except Exception:
        return []


def _fetch_bars_with_source(symbol, n, prefer_tencent=True, throttle=True):
    if prefer_tencent:
        if throttle:
            time.sleep(0.02 + random.random() * 0.04)
        bars = _fetch_tencent_bars(symbol, n)
        if bars:
            return bars, "tencent", True
    if throttle:
        time.sleep(0.02 + random.random() * 0.04)
    bars = _fetch_sina_bars(symbol, n)
    if bars:
        return bars, "sina", False
    bars = _fetch_em_a_bars(symbol, n)
    if bars:
        return bars, "eastmoney", False
    return [], "", False


def fetch_daily_bars(symbol, n=320):
    bars, _source, _ok = _fetch_bars_with_source(
        symbol, n, prefer_tencent=True, throttle=False)
    return bars


def _crypto_universe_rows(arr, limit):
    rows = []
    for x in arr if isinstance(arr, list) else []:
        pair = str(x.get("symbol") or "")
        if not pair.endswith("USDT"):
            continue
        base = pair[:-4]
        if base in CRYPTO_STABLE:
            continue
        lev = False
        for suf in ("UP", "DOWN", "BULL", "BEAR", "3L", "3S"):
            if base.endswith(suf) and len(base) - len(suf) >= 2:
                lev = True
                break
        if lev:
            continue
        qv = _to_float(x.get("quoteVolume"), 0)
        price = _to_float(x.get("lastPrice"))
        if not qv or price is None or qv < 5e6:
            continue
        rows.append({
            "symbol": "cr" + pair, "code": base, "name": base,
            "price": price, "pct": _to_float(x.get("priceChangePercent")),
            "amount": qv, "turnover": None, "market": "crypto",
        })
    rows.sort(key=lambda r: r["amount"], reverse=True)
    return rows[:limit]


def _fetch_crypto_universe_okx(limit=120):
    """Binance 公有行情不可达时的备用: OKX 现货 tickers。"""
    try:
        data = _http_json(OKX_TICKERS_URL, UA, timeout=15)
    except Exception:
        _crypto_src_mark("okx", False)
        return []
    rows = []
    for x in data.get("data") or []:
        inst = str(x.get("instId") or "").upper()
        if not inst.endswith("-USDT"):
            continue
        base = inst[:-5]
        if not base or base in CRYPTO_STABLE:
            continue
        lev = False
        for suf in ("UP", "DOWN", "BULL", "BEAR", "3L", "3S"):
            if base.endswith(suf) and len(base) - len(suf) >= 2:
                lev = True
                break
        if lev:
            continue
        price = _to_float(x.get("last"))
        open24 = _to_float(x.get("open24h"))
        qv = _to_float(x.get("volCcy24h")) or _to_float(x.get("vol24h"))
        if price is None or price <= 0 or not qv or qv < 5e6:
            continue
        pct = ((price / open24 - 1.0) * 100.0) if open24 else None
        rows.append({
            "symbol": "cr" + base + "USDT", "code": base, "name": base,
            "price": price, "pct": pct, "amount": qv,
            "turnover": None, "market": "crypto",
        })
    rows.sort(key=lambda r: r["amount"], reverse=True)
    return rows[:limit]


def _fetch_crypto_universe_coingecko(limit=120):
    """Binance/OKX 均不可达时的兜底: CoinGecko 市值榜(USD 计价, 取前 100~200)。"""
    rows = []
    seen = set()
    # CoinGecko 按币种(而非交易对)返回, 需额外剔除稳定币/封装币/质押凭证
    skip = set(CRYPTO_STABLE) | {
        "USDT", "USDE", "USDS", "BFUSD", "EURC", "WBTC", "WETH", "STETH",
        "WSTETH", "WEETH", "CBBTC", "WBETH", "WSOL", "SUSDE", "USDF",
    }
    for page in (1, 2):
        if len(rows) >= limit:
            break
        try:
            arr = _http_json(COINGECKO_MARKETS_URL.format(page=page), UA, timeout=15)
        except Exception:
            break
        if not isinstance(arr, list) or not arr:
            break
        for x in arr:
            if not isinstance(x, dict):
                continue
            base = str(x.get("symbol") or "").upper()
            if not base or base in skip or base in seen:
                continue
            price = _to_float(x.get("current_price"))
            vol = _to_float(x.get("total_volume"))
            if price is None or price <= 0 or not vol or vol < 5e6:
                continue
            seen.add(base)
            rows.append({
                "symbol": "cr" + base + "USDT", "code": base,
                "name": str(x.get("name") or base), "price": price,
                "pct": _to_float(x.get("price_change_percentage_24h")),
                "amount": vol, "turnover": None, "market": "crypto",
            })
            if len(rows) >= limit:
                break
    rows.sort(key=lambda r: r["amount"], reverse=True)
    return rows[:limit]


def fetch_crypto_universe(limit=120):
    """Binance USDT 现货按 24h 成交额排序; 不可达时回退 OKX -> CoinGecko。"""
    rows = []
    if _crypto_src_ok("binance"):
        try:
            arr = _http_json(BINANCE_ALL_URL, UA, timeout=20)
            rows = _crypto_universe_rows(arr, limit)
            if rows:
                _crypto_src_mark("binance", True)
        except Exception:
            _crypto_src_mark("binance", False)
            rows = []
    if not rows and _crypto_src_ok("okx"):
        try:
            rows = _fetch_crypto_universe_okx(limit)
            if rows:
                _crypto_src_mark("okx", True)
        except Exception:
            _crypto_src_mark("okx", False)
            rows = []
    if not rows:
        rows = _fetch_crypto_universe_coingecko(limit)
    return rows


# 加密行情源熔断: 某源连续失败 2 次后 60 秒内直接跳过, 避免每只币都等超时
_CRYPTO_SRC = {"binance": [0, 0.0], "okx": [0, 0.0], "coinbase": [0, 0.0]}
_CRYPTO_SRC_OFF = 60.0


def _crypto_src_ok(name):
    return time.time() >= _CRYPTO_SRC[name][1]


def _crypto_src_mark(name, ok):
    fails, off = _CRYPTO_SRC[name]
    if ok:
        _CRYPTO_SRC[name] = [0, 0.0]
    else:
        fails += 1
        _CRYPTO_SRC[name] = [fails, time.time() + _CRYPTO_SRC_OFF if fails >= 2 else off]


def _crypto_src_mark_err(name, e):
    """HTTP 400/404 表示该币种在某交易所不存在(主机本身可达), 不算源故障;
    其余异常(超时/断连/451/5xx 等)按失败计, 连续 2 次熔断 60 秒。"""
    if isinstance(e, urllib.error.HTTPError) and e.code in (400, 404):
        _crypto_src_mark(name, True)
    else:
        _crypto_src_mark(name, False)


def _fetch_crypto_bars_src(pair, n=320):
    today = time.strftime("%Y-%m-%d", time.gmtime())
    if _crypto_src_ok("binance"):
        try:
            arr = _http_json(BINANCE_KLINES_URL.format(sym=pair, n=n), UA, timeout=10)
            rows = []
            for k in arr if isinstance(arr, list) else []:
                if not isinstance(k, (list, tuple)) or len(k) < 6:
                    continue
                date = time.strftime("%Y-%m-%d", time.gmtime(float(k[0]) / 1000.0))
                o, c, h, l, v = (_to_float(k[1]), _to_float(k[4]), _to_float(k[2]),
                                 _to_float(k[3]), _to_float(k[5], 0))
                if None in (o, c, h, l) or c <= 0:
                    continue
                rows.append((date, o, c, h, l, v))
                # k[9]=主动买入成交量; 用买卖盘主动成交差作为加密资金流代理
                if len(k) > 9 and v:
                    tb = _to_float(k[9])
                    if tb is not None:
                        _CRYPTO_TAKER.setdefault(pair, {})[date] = max(
                            0.0, min(1.0, tb / v))
            rows = [r for r in rows if r[0] <= today]
            if rows and rows[-1][0] == today:
                rows = rows[:-1]
            frows = _crypto_flow_rows(pair, rows)
            if frows:
                sym = "cr" + pair
                ent = {"ts": time.time(), "rows": frows}
                _load_flow_cache()[sym] = ent
                if cache_db is not None:
                    cache_db.put("flow", sym, ent)
            if rows:
                _crypto_src_mark("binance", True)
                return rows, "binance"
        except Exception as e:
            _crypto_src_mark_err("binance", e)
    if _crypto_src_ok("okx"):
        try:
            inst = pair[:-4] + "-USDT" if pair.endswith("USDT") else pair
            data = _http_json(OKX_CANDLES_URL.format(inst=inst, n=n), UA, timeout=10)
            rows = []
            for k in (data.get("data") or []):
                if len(k) < 6:
                    continue
                date = time.strftime("%Y-%m-%d", time.gmtime(float(k[0]) / 1000.0))
                o, c, h, l, v = (_to_float(k[1]), _to_float(k[4]), _to_float(k[2]),
                                 _to_float(k[3]), _to_float(k[5], 0))
                if None in (o, c, h, l) or c <= 0:
                    continue
                rows.append((date, o, c, h, l, v))
            rows.sort(key=lambda r: r[0])
            rows = [r for r in rows if r[0] <= today]
            if rows and rows[-1][0] == today:
                rows = rows[:-1]
            if rows:
                _crypto_src_mark("okx", True)
                return rows, "okx"
        except Exception as e:
            _crypto_src_mark_err("okx", e)
    # 第三备用: Coinbase Exchange 公共日K(USD 计价, 无地区限制)
    base = pair[:-4] if pair.endswith("USDT") else pair
    if base and base not in CRYPTO_STABLE and _crypto_src_ok("coinbase"):
        try:
            arr = _http_json(COINBASE_CANDLES_URL.format(prod=base + "-USD"),
                             UA, timeout=10)
            rows = []
            for k in arr if isinstance(arr, list) else []:
                # Coinbase K线: [ts, low, high, open, close, volume], 新->旧
                if not isinstance(k, (list, tuple)) or len(k) < 6:
                    continue
                date = time.strftime("%Y-%m-%d", time.gmtime(float(k[0])))
                l_, h_, o_, c_, v_ = (_to_float(k[1]), _to_float(k[2]),
                                     _to_float(k[3]), _to_float(k[4]),
                                     _to_float(k[5], 0))
                if None in (o_, c_, h_, l_) or c_ <= 0:
                    continue
                rows.append((date, o_, c_, h_, l_, v_ or 0))
                # 无主动买入数据时, 用收盘价在当日振幅中的位置近似买盘占比
                if h_ > l_:
                    _CRYPTO_TAKER.setdefault(pair, {}).setdefault(
                        date, max(0.0, min(1.0, (c_ - l_) / (h_ - l_))))
            rows.sort(key=lambda r: r[0])
            rows = [r for r in rows if r[0] <= today]
            if rows and rows[-1][0] == today:
                rows = rows[:-1]
            if rows:
                _crypto_src_mark("coinbase", True)
                frows = _crypto_flow_rows(pair, rows)
                if frows:
                    sym = "cr" + pair
                    ent = {"ts": time.time(), "rows": frows}
                    _load_flow_cache()[sym] = ent
                    if cache_db is not None:
                        cache_db.put("flow", sym, ent)
                return rows[-n:] if n else rows, "coinbase"
        except Exception as e:
            _crypto_src_mark_err("coinbase", e)
    return [], ""


def fetch_crypto_bars(pair, n=320):
    return _fetch_crypto_bars_src(pair, n)[0]


def _crypto_flow_rows(pair, bars):
    """把 Binance 主动买入占比转成与股票资金流同构的行。"""
    tmap = _CRYPTO_TAKER.get(pair) or {}
    out = []
    for date, _o, c, _h, _l, v in bars:
        r = tmap.get(date)
        if r is None or not v or not c:
            continue
        net = (2.0 * r - 1.0)
        pct = net * 100.0
        out.append({"d": date, "main": net * v * c, "super": net * v * c,
                    "main_pct": pct, "super_pct": pct, "close": c, "pct": 0.0})
    return out


def _us_money(v):
    x = str(v or "").replace("$", "").replace(",", "").replace("%", "").strip()
    if x in ("", "N/A", "--", "-"):
        return None
    try:
        return float(x)
    except (TypeError, ValueError):
        return None


# 海外源熔断: Yahoo/Nasdaq 连续失败后暂停 10 分钟, 避免每次运行都等超时
_SRC_LOCK = threading.Lock()
_SRC_STATE = {"yahoo": [0, 0.0], "nasdaq": [0, 0.0], "emlist": [0, 0.0]}
_SRC_TTL = 600.0


def _src_ok(name):
    with _SRC_LOCK:
        return time.time() >= _SRC_STATE[name][1]


def _src_mark(name, ok):
    with _SRC_LOCK:
        fails, off = _SRC_STATE[name]
        if ok:
            _SRC_STATE[name] = [0, 0.0]
        else:
            fails += 1
            # 连续失败后短暂熔断 60 秒(而非 10 分钟), 网络恢复后能尽快重新启用
            _SRC_STATE[name] = [fails, time.time() + 60.0 if fails >= 2 else off]


_YAHOO_PROBE = {"ts": 0.0, "ok": None}


def _yahoo_probe():
    """探测 Yahoo 是否真的可用(代理开/关都适用); 失败 60 秒后可重试, 避免联网瞬间误判长期无数据。"""
    now = time.time()
    if _YAHOO_PROBE["ok"] is not None and now - _YAHOO_PROBE["ts"] < _SRC_TTL:
        if _YAHOO_PROBE["ok"] or now - _YAHOO_PROBE["ts"] < 60.0:
            return _YAHOO_PROBE["ok"]
    ok = False
    for _ in range(2):
        try:
            _http(YAHOO_BASE + "/v8/finance/chart/SPY?interval=1d&range=1d",
                  UA, timeout=4)
            ok = True
            break
        except Exception:
            ok = False
    _YAHOO_PROBE.update(ts=now, ok=ok)
    with _SRC_LOCK:
        _SRC_STATE["yahoo"] = [0, 0.0] if ok else [2, now + 60.0]
    return ok


# 美股 code -> 东财市场号(105=纳斯达克,106=纽交所,107=美交所)
_EM_US_MARKET = {}


def _fetch_us_universe_em(limit=150):
    """东方财富美股列表(国内直连), 含价格/涨跌幅/成交额/市值/PE/PB/行业。"""
    out = []
    seen = set()
    page = 1
    max_page = max(2, limit // 100 + 3)
    while len(out) < limit and page <= max_page:
        try:
            data = _http_json(EM_US_LIST_URL.format(page=page), UA, timeout=12)
        except Exception:
            break
        rows = (data.get("data") or {}).get("diff") or []
        if not rows:
            break
        for r in rows:
            raw_code = str(r.get("f12") or "").strip().upper()
            price = _to_float(r.get("f2"))
            vol = _to_float(r.get("f5"), 0) or 0
            if not raw_code or price is None or price <= 0 or vol <= 0:
                continue
            code = raw_code.replace("_", ".")
            if code in seen:
                continue
            seen.add(code)
            mkt = int(r.get("f13") or 0) or None
            if mkt:
                _EM_US_MARKET[code] = mkt
            amount = _to_float(r.get("f6"))
            out.append({
                "symbol": "us" + code, "code": code,
                "em_code": raw_code,
                "em_secid": f"{mkt}.{raw_code}" if mkt else None,
                "name": str(r.get("f14") or code),
                "price": price,
                "pct": _to_float(r.get("f3")),
                "amount": amount if amount is not None else vol * price,
                "volume": vol,
                "high": _to_float(r.get("f15")),
                "low": _to_float(r.get("f16")),
                "open": _to_float(r.get("f17")),
                "prev_close": _to_float(r.get("f18")),
                "market_cap": _to_float(r.get("f20"), 0) or 0,
                "pe": _to_float(r.get("f9")),
                "pb": _to_float(r.get("f23")),
                "lb": _to_float(r.get("f10")),
                "hs": _to_float(r.get("f8")),
                "industry": r.get("f100") if r.get("f100") not in (None, "-") else None,
                "turnover": None, "market": "us",
            })
        if len(rows) < 100:
            break
        page += 1
    out.sort(key=lambda x: x["amount"], reverse=True)
    return out[:limit]


def _parse_em_kline_lines(data, n=None):
    rows = []
    for line in (data or {}).get("klines") or []:
        p = str(line).split(",")
        if len(p) < 6:
            continue
        try:
            date = p[0][:10]
            o, c, h, l, v = (float(p[1]), float(p[2]), float(p[3]),
                             float(p[4]), float(p[5]))
        except (TypeError, ValueError):
            continue
        if c <= 0:
            continue
        rows.append((date, o, c, h, l, v))
    return rows[-n:] if n else rows


def _fetch_em_kline_secid(secid, n=320):
    """东财通用日K(前复权), secid 形如 1.600519 / 116.00700 / 105.AAPL。"""
    if not secid:
        return []
    try:
        data = _http_json(EM_KLINE_URL.format(secid=secid, n=max(10, int(n))),
                          UA, timeout=12)
        return _parse_em_kline_lines(data.get("data") or {}, n)
    except Exception:
        return []


def _fetch_em_us_bars(code, n=320, market_id=None, em_code=None):
    """东方财富美股日K(前复权), 代码 BRK.B -> BRK_B。"""
    raw_code = em_code or str(code).replace(".", "_").upper()
    ids = []
    if market_id:
        ids.append(int(market_id))
    for m in (105, 106, 107):
        if m not in ids:
            ids.append(m)
    for m in ids:
        rows = _fetch_em_kline_secid(f"{m}.{raw_code}", n)
        if rows:
            _EM_US_MARKET[code] = m
            return rows
    return []


def _fetch_em_index_bars(n=320):
    for secid in EM_US_INDEX_SECIDS:
        rows = _fetch_em_kline_secid(secid, n)
        if rows:
            return rows
    return []


def _yahoo_screener_rows(start, count=250):
    if not _yahoo_probe() or not _src_ok("yahoo"):
        return []
    hdr = {"User-Agent": UA["User-Agent"],
           "Accept": "application/json, text/plain, */*"}
    url = YAHOO_SCREENER_URL.format(count=count, start=start)
    try:
        data = _http_json(url, hdr, timeout=8)
        res = (data.get("finance") or {}).get("result") or []
        _src_mark("yahoo", True)
        return (res[0].get("quotes") or []) if res else []
    except Exception:
        _src_mark("yahoo", False)
        return []


def _fetch_us_universe_nasdaq(limit=150):
    """东财/Yahoo 都不可用时的 Nasdaq screener 兜底(海外源, 当前可能不可达)。"""
    if not _src_ok("nasdaq"):
        return []
    hdr = {"User-Agent": UA["User-Agent"], "Referer": "https://www.nasdaq.com/",
           "Accept": "application/json, text/plain, */*"}
    try:
        data = _http_json(NASDAQ_SCREENER_URL, hdr, timeout=12)
        _src_mark("nasdaq", True)
    except Exception:
        _src_mark("nasdaq", False)
        return []
    rows = (((data.get("data") or {}).get("rows")) or [])
    out = []
    for r in rows:
        sym = str(r.get("symbol") or "").strip()
        price = _us_money(r.get("lastsale"))
        volume = _us_money(r.get("volume")) or 0
        cap = _us_money(r.get("marketCap")) or 0
        if not sym or price is None or price <= 0 or volume <= 0:
            continue
        out.append({
            "symbol": "us" + sym, "code": sym,
            "name": str(r.get("name") or sym), "price": price,
            "pct": _us_money(r.get("pctchange")), "amount": volume * price,
            "volume": volume, "high": None, "low": None, "open": None,
            "market_cap": cap, "sector": r.get("sector"),
            "industry": r.get("industry"),
            "turnover": None, "market": "us",
        })
    out.sort(key=lambda x: x["amount"], reverse=True)
    return out[:limit]


def _fetch_us_universe_yahoo(limit=150):
    """Yahoo 预置筛选(most_actives)美股列表(预留海外源, 需可访问 Yahoo)。"""
    out = []
    seen = set()
    start = 0
    while len(out) < limit and start < 1000:
        page = _yahoo_screener_rows(start, 250)
        if not page:
            break
        for r in page:
            sym = str(r.get("symbol") or "").strip().upper()
            price = _to_float(r.get("regularMarketPrice"))
            if not sym or price is None or price <= 0 or sym in seen:
                continue
            seen.add(sym)
            vol = _to_float(r.get("regularMarketVolume"), 0) or 0
            adv10 = _to_float(r.get("averageDailyVolume10Day"))
            shares = _to_float(r.get("sharesOutstanding"))
            lb = round(vol / adv10, 2) if adv10 and adv10 > 0 else None
            hs = round(vol / shares * 100.0, 3) if shares and shares > 0 else None
            out.append({
                "symbol": "us" + sym, "code": sym,
                "name": str(r.get("longName") or r.get("shortName") or sym),
                "price": price,
                "pct": _to_float(r.get("regularMarketChangePercent")),
                "amount": vol * price,
                "volume": vol,
                "high": _to_float(r.get("regularMarketDayHigh")),
                "low": _to_float(r.get("regularMarketDayLow")),
                "open": _to_float(r.get("regularMarketOpen")),
                "prev_close": _to_float(r.get("regularMarketPreviousClose")),
                "market_cap": _to_float(r.get("marketCap"), 0) or 0,
                "pe": _to_float(r.get("trailingPE")),
                "pb": _to_float(r.get("priceToBook")),
                "lb": lb, "hs": hs,
                "shares": shares,
                "sector": r.get("sector"),
                "industry": r.get("industry"),
                "turnover": None, "market": "us",
            })
        if len(page) < 250:
            break
        start += 250
    out.sort(key=lambda x: x["amount"], reverse=True)
    return out[:limit]


def fetch_us_universe(limit=150):
    """美股池: 默认 Yahoo; Yahoo 不可达时自动回退东方财富(国内直连)。

    FINA_US_SOURCE=em 可强制东财优先; Yahoo 地址可用 FINA_YAHOO_BASE 替换。
    """
    if US_SOURCE == "em":
        out = _fetch_us_universe_em(limit)
        if out:
            return out
    out = _fetch_us_universe_yahoo(limit)
    if out:
        return out
    out = _fetch_us_universe_em(limit)
    if out:
        return out
    return _fetch_us_universe_nasdaq(limit)


def _yahoo_daily_bars(sym, n=320):
    if not _yahoo_probe() or not _src_ok("yahoo"):
        return []
    url_sym = urllib.parse.quote(str(sym).replace(".", "-"), safe="")
    rng = "6mo" if n <= 60 else "2y"
    try:
        data = _http_json(YAHOO_DAILY_URL.format(sym=url_sym, rng=rng),
                          UA, timeout=8)
        res = ((data.get("chart") or {}).get("result") or [])
    except Exception:
        _src_mark("yahoo", False)
        return []
    if not res:
        return []
    meta = res[0].get("meta") or {}
    ts = res[0].get("timestamp") or []
    q = (res[0].get("indicators", {}).get("quote") or [{}])[0]
    closes = q.get("close") or []
    opens = q.get("open") or []
    highs = q.get("high") or []
    lows = q.get("low") or []
    vols = q.get("volume") or []
    off = int(meta.get("gmtoffset") or 0)
    out = []
    for i, t in enumerate(ts):
        c = closes[i] if i < len(closes) else None
        if c is None:
            continue
        o = opens[i] if i < len(opens) else c
        h = highs[i] if i < len(highs) else c
        l = lows[i] if i < len(lows) else c
        v = vols[i] if i < len(vols) else 0
        if None in (o, h, l) or c <= 0:
            continue
        date = time.strftime("%Y-%m-%d", time.gmtime(float(t) + off))
        out.append((date, float(o), float(c), float(h), float(l), float(v or 0)))
    out.sort(key=lambda x: x[0])
    if out:
        _src_mark("yahoo", True)
    return out[-n:]


def _nasdaq_daily_bars(sym, n=320):
    if not _src_ok("nasdaq"):
        return []
    fromdate = time.strftime("%Y-%m-%d", time.localtime(time.time() - max(60, n * 2) * 86400))
    hdr = {"User-Agent": UA["User-Agent"], "Referer": "https://www.nasdaq.com/",
           "Accept": "application/json, text/plain, */*"}
    try:
        data = _http_json(NASDAQ_HIST_URL.format(sym=sym, fromdate=fromdate, n=n),
                          hdr, timeout=10)
    except Exception:
        _src_mark("nasdaq", False)
        return []
    rows = (((data.get("data") or {}).get("tradesTable") or {}).get("rows") or [])
    out = []
    for r in rows:
        try:
            dt = time.strptime(str(r.get("date") or ""), "%m/%d/%Y")
            date = time.strftime("%Y-%m-%d", dt)
        except Exception:
            continue
        c = _us_money(r.get("close"))
        if c is None:
            continue
        out.append((date, _us_money(r.get("open")) or c, c,
                    _us_money(r.get("high")) or c, _us_money(r.get("low")) or c,
                    _us_money(r.get("volume")) or 0))
    out.sort(key=lambda x: x[0])
    if out:
        _src_mark("nasdaq", True)
    return out[-n:]


def _fetch_us_bars_src(sym, n=320):
    """美股日K: 默认 Yahoo; 不可达时自动回退东财(国内直连)/Nasdaq。"""
    ticker = str(sym)
    if ticker.startswith("us") and len(ticker) > 2:
        ticker = ticker[2:]
    if US_SOURCE != "em":
        bars = _yahoo_daily_bars(ticker, n)
        if bars:
            return bars, "yahoo"
    bars = _fetch_em_us_bars(ticker, n, _EM_US_MARKET.get(ticker.upper()))
    if bars:
        return bars, "eastmoney"
    try:
        bars = _yahoo_daily_bars(ticker, n)
        if bars:
            return bars, "yahoo"
    except Exception:
        _src_mark("yahoo", False)
    try:
        bars = _nasdaq_daily_bars(ticker, n)
        if bars:
            return bars, "nasdaq"
    except Exception:
        _src_mark("nasdaq", False)
    return [], ""


def fetch_us_bars(sym, n=320):
    return _fetch_us_bars_src(sym, n)[0]


def fetch_us_index_bars(n=320):
    if US_SOURCE != "em":
        for sym in ("^GSPC", "SPY"):
            bars = _yahoo_daily_bars(sym, n)
            if bars:
                return bars
    bars = _fetch_em_index_bars(n)
    if bars:
        return bars
    # 指数源都不可用: 用 SPY/QQQ 日K(东财/腾讯/Nasdaq)近似代表美股大盘
    for sym in ("SPY", "QQQ"):
        bars = _fetch_us_bars_src(sym, n)[0]
        if bars:
            return bars
    for sym in ("^GSPC", "SPY"):
        bars = _yahoo_daily_bars(sym, n)
        if bars:
            return bars
    return []


def fetch_index_bars(n=320):
    for sym in (INDEX_SYMBOL, "sh000001"):
        bars = fetch_daily_bars(sym, n)
        if bars:
            return bars
    return []


def _load_cache(path=CACHE_FILE):
    if cache_db is not None:
        bars = {k: v["data"] for k, v in cache_db.load_all("factor_bars").items()
                if isinstance(v.get("data"), dict) and v["data"].get("rows")}
        miss = {k: float(v["data"]) for k, v in
                cache_db.load_all("factor_miss").items()
                if isinstance(v.get("data"), (int, float))}
        if bars or miss:
            return {"bars": bars, "miss": miss}
    try:
        with open(path, "r", encoding="utf-8") as f:
            data = json.load(f)
        if data.get("_version") != CACHE_VERSION:
            return {"bars": {}, "miss": {}}
        cache = {"bars": data.get("bars") or {}, "miss": data.get("miss") or {}}
        if cache_db is not None and cache["bars"]:
            _save_cache(cache, path)        # 旧 JSON 一次性导入 SQLite
        return cache
    except Exception:
        return {"bars": {}, "miss": {}}


def _save_cache(cache, path=CACHE_FILE):
    cutoff = time.time() - 7 * 86400
    bars = {k: v for k, v in (cache.get("bars") or {}).items()
            if (_to_float(v.get("ts"), 0) or 0) >= cutoff}
    miss = {k: ts for k, ts in (cache.get("miss") or {}).items()
            if (_to_float(ts, 0) or 0) >= cutoff}
    if cache_db is not None:
        cache_db.put_many("factor_bars", bars)
        cache_db.put_many("factor_miss", miss)
        cache_db.prune("factor_bars", 7 * 86400)
        cache_db.prune("factor_miss", 7 * 86400)
        return
    try:
        payload = {
            "_version": CACHE_VERSION,
            "_saved_at": time.strftime("%Y-%m-%d %H:%M:%S"),
            "bars": bars,
            "miss": miss,
        }
        tmp = path + ".tmp"
        with open(tmp, "w", encoding="utf-8") as f:
            json.dump(payload, f, ensure_ascii=False, separators=(",", ":"))
        os.replace(tmp, path)
    except Exception:
        pass


def fetch_universe_bars(symbols, n=320, cache=None, workers=4,
                        progress_cb=None, cancel_event=None, market="a"):
    """并发抓取股票/币种日K; 返回 (bars_by_symbol, cache_hits, sources)。"""
    cache = cache if cache is not None else {"bars": {}, "miss": {}}
    now = time.time()
    result = {}
    sources = {"tencent": 0, "sina": 0, "binance": 0, "okx": 0,
               "coinbase": 0, "eastmoney": 0, "yahoo": 0, "nasdaq": 0}
    hits = 0
    fails = 0
    lock = threading.Lock()
    throttle_lock = threading.Lock()
    tstate = {"fails": 0, "off_until": 0.0}

    def task(sym):
        entry = cache["bars"].get(sym)
        if entry and now - float(entry.get("ts") or 0) < CACHE_TTL \
                and int(entry.get("n") or 0) >= int(n * 0.8):
            try:
                return sym, [tuple(r) for r in entry.get("rows") or []], entry.get("src") or "tencent", True
            except Exception:
                pass
        if entry and entry.get("rows"):
            try:
                stale_rows = [tuple(r) for r in entry.get("rows") or []]
            except Exception:
                stale_rows = []
        else:
            stale_rows = []
        miss = cache["miss"].get(sym)
        if miss and now - float(miss) < MISS_TTL:
            if stale_rows:
                return sym, stale_rows, entry.get("src") or "cache", True
            return sym, [], "", False
        _check(cancel_event)
        with throttle_lock:
            time.sleep(0.02 + random.random() * 0.04)
        if market == "crypto":
            bars, src = _fetch_crypto_bars_src(sym[2:], n)
            tencent_ok = False
            use_tencent = False
        elif market == "us":
            bars, src = _fetch_us_bars_src(sym[2:], n)
            tencent_ok = False
            use_tencent = False
        else:
            with lock:
                use_tencent = time.time() >= tstate["off_until"]
            bars, src, tencent_ok = _fetch_bars_with_source(
                sym, n, prefer_tencent=use_tencent, throttle=False)
        if use_tencent:
            with lock:
                if tencent_ok:
                    tstate["fails"] = 0
                else:
                    tstate["fails"] += 1
                    if tstate["fails"] >= 5:
                        tstate["off_until"] = time.time() + 600.0
        if bars:
            cache["bars"][sym] = {
                "asof": bars[-1][0],
                "ts": time.time(),
                "n": len(bars),
                "src": src,
                "rows": [[b[0], round(b[1], 10), round(b[2], 10),
                          round(b[3], 10), round(b[4], 10), round(b[5], 6)] for b in bars],
            }
            cache["miss"].pop(sym, None)
            return sym, bars, src, False
        # 实时源全部失败时, 用缓存里已有的旧K线兜底(不刷新 ts, 10 分钟内不重复打接口)
        if stale_rows:
            cache["miss"][sym] = time.time()
            return sym, stale_rows, entry.get("src") or "cache", True
        cache["miss"][sym] = time.time()
        return sym, [], "", False

    total = len(symbols)
    with ThreadPoolExecutor(max_workers=max(1, workers)) as ex:
        futs = [ex.submit(task, s) for s in symbols]
        for i, fut in enumerate(as_completed(futs)):
            _check(cancel_event)
            try:
                sym, bars, src, hit = fut.result()
            except Cancelled:
                raise
            except Exception:
                continue
            if bars:
                with lock:
                    result[sym] = bars
                    if hit:
                        hits += 1
                    if src in sources:
                        sources[src] += 1
            else:
                with lock:
                    fails += 1
            if market == "crypto":
                msg = (f"日K {i + 1}/{total} · 缓存 {hits} · 币安 {sources['binance']}"
                       f" · 欧易 {sources['okx']} · Coinbase {sources['coinbase']}"
                       f" · 失败 {fails}")
            elif market == "us":
                msg = (f"日K {i + 1}/{total} · 缓存 {hits} · 东财 {sources['eastmoney']}"
                       f" · Yahoo {sources['yahoo']} · 失败 {fails}")
            else:
                msg = (f"日K {i + 1}/{total} · 缓存 {hits} · 腾讯 {sources['tencent']}"
                       f" · 新浪 {sources['sina']} · 失败 {fails}")
            _emit(progress_cb, "bars", i + 1, total, msg)
    return result, hits, sources


# ---------------------------------------------------------------------------
# 因子计算
# ---------------------------------------------------------------------------

def _forward_return_dates(bars_by_date, dates, di, horizon, entry_lag=1,
                          return_mode="open_to_close"):
    """按面板交易日历对齐前瞻收益; 停牌/缺失日返回 None, 不跨日填补。"""
    entry_di = di + entry_lag
    exit_di = di + horizon
    if entry_di >= len(dates) or exit_di >= len(dates):
        return None
    entry_bar = bars_by_date.get(dates[entry_di])
    exit_bar = bars_by_date.get(dates[exit_di])
    if entry_bar is None or exit_bar is None:
        return None
    entry = entry_bar[1] if return_mode == "open_to_close" else entry_bar[2]
    exit_price = exit_bar[2]
    if entry is None or entry <= 0 or exit_price is None:
        return None
    return exit_price / entry - 1.0


def _entry_gap(bars_by_date, dates, di, entry_lag=1):
    """信号日收盘 -> 次日开盘的跳空幅度; 缺失返回 None。"""
    if di + entry_lag >= len(dates):
        return None
    cur = bars_by_date.get(dates[di])
    ent = bars_by_date.get(dates[di + entry_lag])
    if cur is None or ent is None:
        return None
    c, o = cur[2], ent[1]
    if not c or c <= 0 or o is None or o <= 0:
        return None
    return o / c - 1.0


def _index_regime(index_bars, n=20):
    """指数是否站上 MA20(用于买入标注的市场环境过滤)。"""
    closes = [b[2] for b in index_bars if b and b[2] is not None]
    if len(closes) <= n:
        return None
    ma = sum(closes[-n:]) / float(n)
    return closes[-1] >= ma


def _index_regime_series(index_bars, n=20):
    """每个交易日的市场状态: {date: bool(指数收盘 >= MA20)}。"""
    out = {}
    closes, dates = [], []
    for b in index_bars or []:
        if b and b[2] is not None:
            closes.append(b[2])
            dates.append(b[0])
    for i in range(n - 1, len(closes)):
        ma = sum(closes[i - n + 1:i + 1]) / float(n)
        out[dates[i]] = closes[i] >= ma
    return out


def _indicators(bars):
    n = len(bars)
    d = [b[0] for b in bars]
    o = [b[1] for b in bars]
    c = [b[2] for b in bars]
    h = [b[3] for b in bars]
    l = [b[4] for b in bars]
    v = [b[5] for b in bars]
    r = [None] * n
    logr = [None] * n
    for i in range(1, n):
        if c[i - 1] > 0 and c[i] > 0:
            r[i] = c[i] / c[i - 1] - 1.0
            logr[i] = math.log(c[i] / c[i - 1])

    tr = [None] * n
    for i in range(n):
        if i == 0:
            tr[i] = h[i] - l[i]
        else:
            tr[i] = max(h[i] - l[i], abs(h[i] - c[i - 1]), abs(l[i] - c[i - 1]))
    atr = [None] * n
    if n >= 14:
        atr[13] = sum(tr[:14]) / 14.0
        for i in range(14, n):
            atr[i] = (atr[i - 1] * 13.0 + tr[i]) / 14.0

    ema12 = [None] * n
    ema26 = [None] * n
    if n:
        ema12[0] = ema26[0] = c[0]
        for i in range(1, n):
            ema12[i] = ema12[i - 1] + (c[i] - ema12[i - 1]) * 2.0 / 13.0
            ema26[i] = ema26[i - 1] + (c[i] - ema26[i - 1]) * 2.0 / 27.0
    macd = [None if ema12[i] is None else ema12[i] - ema26[i] for i in range(n)]
    signal = [None] * n
    if n:
        signal[0] = macd[0]
        for i in range(1, n):
            signal[i] = signal[i - 1] + (macd[i] - signal[i - 1]) * 2.0 / 10.0

    ag = [0.0] * n
    al = [0.0] * n
    rsi = [None] * n
    if n > 14:
        ag[14] = sum(max(r[i] or 0.0, 0.0) for i in range(1, 15)) / 14.0
        al[14] = sum(max(-(r[i] or 0.0), 0.0) for i in range(1, 15)) / 14.0
        for i in range(15, n):
            ag[i] = (ag[i - 1] * 13.0 + max(r[i] or 0.0, 0.0)) / 14.0
            al[i] = (al[i - 1] * 13.0 + max(-(r[i] or 0.0), 0.0)) / 14.0
        for i in range(14, n):
            rsi[i] = 100.0 if al[i] <= 0 else 100.0 - 100.0 / (1.0 + ag[i] / al[i])

    obv = [0.0] * n
    for i in range(1, n):
        obv[i] = obv[i - 1] + (v[i] if (r[i] or 0.0) > 0 else
                               (-v[i] if (r[i] or 0.0) < 0 else 0.0))
    return d, o, c, h, l, v, r, logr, atr, macd, signal, rsi, obv


def _mfi(o, h, l, c, v, i, window=14):
    if i < window:
        return None
    pos = neg = 0.0
    for j in range(i - window + 1, i + 1):
        tp = (h[j] + l[j] + c[j]) / 3.0
        tpp = (h[j - 1] + l[j - 1] + c[j - 1]) / 3.0
        raw = tp * v[j]
        if tp > tpp:
            pos += raw
        elif tp < tpp:
            neg += raw
    if pos + neg <= 0:
        return None
    ratio = pos / neg if neg > 0 else 1e9
    return ((100.0 - 100.0 / (1.0 + ratio)) - 50.0) / 50.0


def _roll_mean_std(xs, k):
    """滑窗均值/样本标准差(有效值), O(n); 返回 [(n, mean, std) 或 None]。"""
    n = len(xs)
    cnt = [0] * (n + 1)
    s1 = [0.0] * (n + 1)
    s2 = [0.0] * (n + 1)
    for i in range(n):
        a = xs[i]
        av = a is not None and math.isfinite(a)
        cnt[i + 1] = cnt[i] + (1 if av else 0)
        s1[i + 1] = s1[i] + (a if av else 0.0)
        s2[i + 1] = s2[i] + (a * a if av else 0.0)
    out = [None] * n
    for i in range(k - 1, n):
        j = i - k + 1
        m = cnt[i + 1] - cnt[j]
        if not m:
            continue
        mean = (s1[i + 1] - s1[j]) / m
        std = None
        if m > 1:
            var = (s2[i + 1] - s2[j] - m * mean * mean) / (m - 1)
            std = math.sqrt(var) if var > 0 else 0.0
        out[i] = (m, mean, std)
    return out


def _roll_corr(xs, ys, k):
    """滑窗成对完整 Pearson 相关, O(n)。"""
    n = len(xs)
    cnt = [0] * (n + 1)
    sx = [0.0] * (n + 1)
    sy = [0.0] * (n + 1)
    sxx = [0.0] * (n + 1)
    syy = [0.0] * (n + 1)
    sxy = [0.0] * (n + 1)
    for i in range(n):
        a, b = xs[i], ys[i]
        ok = (a is not None and b is not None
              and math.isfinite(a) and math.isfinite(b))
        cnt[i + 1] = cnt[i] + (1 if ok else 0)
        if ok:
            sx[i + 1] = sx[i] + a
            sy[i + 1] = sy[i] + b
            sxx[i + 1] = sxx[i] + a * a
            syy[i + 1] = syy[i] + b * b
            sxy[i + 1] = sxy[i] + a * b
        else:
            sx[i + 1], sy[i + 1] = sx[i], sy[i]
            sxx[i + 1], syy[i + 1], sxy[i + 1] = sxx[i], syy[i], sxy[i]
    out = [None] * n
    for i in range(k - 1, n):
        j = i - k + 1
        m = cnt[i + 1] - cnt[j]
        if m < 5:
            continue
        ax = sx[i + 1] - sx[j]
        ay = sy[i + 1] - sy[j]
        vx = sxx[i + 1] - sxx[j] - ax * ax / m
        vy = syy[i + 1] - syy[j] - ay * ay / m
        if vx <= 0 or vy <= 0:
            continue
        cov = sxy[i + 1] - sxy[j] - ax * ay / m
        out[i] = cov / math.sqrt(vx * vy)
    return out


def _roll_pct_rank(xs, k):
    """当前值在最近 k 个有效值中的分位(0~1)。"""
    out = [None] * len(xs)
    win = []
    for i, x in enumerate(xs):
        if x is not None:
            bisect.insort(win, x)
        if i >= k:
            y = xs[i - k]
            if y is not None:
                j = bisect.bisect_left(win, y)
                if j < len(win):
                    win.pop(j)
        if x is not None and len(win) > 1:
            j = bisect.bisect_left(win, x)
            out[i] = j / float(len(win) - 1)
    return out


def _roll_mean(xs, k):
    stats = _roll_mean_std(xs, k)
    return [None if s is None else s[1] for s in stats]


def _roll_sum(xs, k):
    """滑窗求和; 窗口内有 None 时返回 None。"""
    out = [None] * len(xs)
    total = 0.0
    bad = 0
    for i, x in enumerate(xs):
        if x is None:
            bad += 1
        else:
            total += x
        if i >= k:
            y = xs[i - k]
            if y is None:
                bad -= 1
            else:
                total -= y
        if i >= k - 1 and bad == 0:
            out[i] = total
    return out


def _ema_series(xs, n):
    out = [None] * len(xs)
    a = 2.0 / (n + 1.0)
    prev = None
    for i, x in enumerate(xs):
        if x is None:
            continue
        prev = x if prev is None else prev + a * (x - prev)
        out[i] = prev
    return out


def _rsi_series(c, n):
    out = [None] * len(c)
    ag = al = None
    for i in range(1, len(c)):
        ch = c[i] - c[i - 1]
        g, l_ = max(ch, 0.0), max(-ch, 0.0)
        if ag is None:
            ag, al = g, l_
        else:
            ag = (ag * (n - 1) + g) / n
            al = (al * (n - 1) + l_) / n
        if i >= n:
            if al == 0 and ag == 0:
                out[i] = 50.0
            elif al == 0:
                out[i] = 100.0
            else:
                out[i] = 100.0 - 100.0 / (1.0 + ag / al)
    return out


def _kdj_series(h, l, c, n=9, m1=3, m2=3):
    ln = len(c)
    k = [None] * ln
    d = [None] * ln
    j = [None] * ln
    pk = pd = 50.0
    for i in range(n - 1, ln):
        hh, ll = max(h[i - n + 1:i + 1]), min(l[i - n + 1:i + 1])
        rsv = 50.0 if hh <= ll else (c[i] - ll) / (hh - ll) * 100.0
        pk = (m1 - 1) * pk / m1 + rsv / m1
        pd = (m2 - 1) * pd / m2 + pk / m2
        k[i], d[i], j[i] = pk, pd, 3.0 * pk - 2.0 * pd
    return k, d, j


def _boll_series(c, n=20, mult=2.0):
    st = _roll_mean_std(c, n)
    mid = [None] * len(c)
    up = [None] * len(c)
    low = [None] * len(c)
    for i, s in enumerate(st):
        if s and s[2] is not None:
            mid[i] = s[1]
            up[i] = s[1] + mult * s[2]
            low[i] = s[1] - mult * s[2]
    return mid, up, low


def _wr_series(h, l, c, n=14):
    out = [None] * len(c)
    for i in range(n - 1, len(c)):
        hh, ll = max(h[i - n + 1:i + 1]), min(l[i - n + 1:i + 1])
        out[i] = None if hh <= ll else (hh - c[i]) / (hh - ll) * 100.0
    return out


def _aroon_osc_series(h, l, n=25):
    """Aroon 振荡器: (AroonUp - AroonDown)/100, 窗口 n+1 日, 取值 [-1, 1]。"""
    ln = len(h)
    out = [None] * ln
    for i in range(n, ln):
        hh = max(h[i - n:i + 1])
        ll = min(l[i - n:i + 1])
        since_hi = since_lo = n
        for j in range(i, i - n - 1, -1):
            if h[j] >= hh:
                since_hi = i - j
                break
        for j in range(i, i - n - 1, -1):
            if l[j] <= ll:
                since_lo = i - j
                break
        up = 100.0 * (n - since_hi) / n
        dn = 100.0 * (n - since_lo) / n
        out[i] = (up - dn) / 100.0
    return out


def _cci_series(h, l, c, n=20):
    ln = len(c)
    tp = [(h[i] + l[i] + c[i]) / 3.0 for i in range(ln)]
    ma = _roll_mean(tp, n)
    out = [None] * ln
    for i in range(n - 1, ln):
        if ma[i] is None:
            continue
        md = sum(abs(tp[j] - ma[i]) for j in range(i - n + 1, i + 1)) / n
        out[i] = None if md <= 0 else (tp[i] - ma[i]) / (0.015 * md)
    return out


def _adx_series(h, l, c, n=14):
    ln = len(c)
    tr = [0.0] * ln
    pdm = [0.0] * ln
    ndm = [0.0] * ln
    for i in range(1, ln):
        tr[i] = max(h[i] - l[i], abs(h[i] - c[i - 1]), abs(l[i] - c[i - 1]))
        up, dn = h[i] - h[i - 1], l[i - 1] - l[i]
        pdm[i] = up if up > dn and up > 0 else 0.0
        ndm[i] = dn if dn > up and dn > 0 else 0.0
    if ln <= n:
        return [None] * ln, [None] * ln, [None] * ln
    atr = [0.0] * ln
    sp = [0.0] * ln
    sn = [0.0] * ln
    atr[n] = sum(tr[1:n + 1])
    sp[n] = sum(pdm[1:n + 1])
    sn[n] = sum(ndm[1:n + 1])
    for i in range(n + 1, ln):
        atr[i] = atr[i - 1] - atr[i - 1] / n + tr[i]
        sp[i] = sp[i - 1] - sp[i - 1] / n + pdm[i]
        sn[i] = sn[i - 1] - sn[i - 1] / n + ndm[i]
    pdi = [None] * ln
    ndi = [None] * ln
    dx = [None] * ln
    for i in range(n, ln):
        if atr[i] > 0:
            pdi[i] = 100.0 * sp[i] / atr[i]
            ndi[i] = 100.0 * sn[i] / atr[i]
            s = pdi[i] + ndi[i]
            dx[i] = 0.0 if s <= 0 else 100.0 * abs(pdi[i] - ndi[i]) / s
    adx = _roll_mean(dx, n)
    return pdi, ndi, adx


def _trix_series(c, n=12):
    e1 = _ema_series(c, n)
    e2 = _ema_series(e1, n)
    e3 = _ema_series(e2, n)
    out = [None] * len(c)
    for i in range(1, len(c)):
        if e3[i] is not None and e3[i - 1] and e3[i - 1] > 0:
            out[i] = e3[i] / e3[i - 1] - 1.0
    return out


def _cross_fresh(diff, max_age=20):
    """交叉信号新鲜度: 方向 × max(0, 1-距上次交叉天数/20)。
    比"当日金叉/死叉"的 0/±1 事件因子更连续、噪声更低。"""
    out = [None] * len(diff)
    state = None
    age = 0
    for i, x in enumerate(diff):
        if x is None:
            continue
        s = 1 if x > 0 else (-1 if x < 0 else 0)
        if s == 0:
            continue
        if state is None or s != state:
            state, age = s, 1
        else:
            age += 1
        out[i] = state * max(0.0, 1.0 - min(age, max_age) / float(max_age))
    return out


def _roll_skew_kurt(xs, k):
    """滑窗偏度/超额峰度(总体矩), O(n)。"""
    n = len(xs)
    cnt = [0] * (n + 1)
    s1 = [0.0] * (n + 1)
    s2 = [0.0] * (n + 1)
    s3 = [0.0] * (n + 1)
    s4 = [0.0] * (n + 1)
    for i in range(n):
        a = xs[i]
        ok = a is not None and math.isfinite(a)
        cnt[i + 1] = cnt[i] + (1 if ok else 0)
        if ok:
            a2 = a * a
            s1[i + 1] = s1[i] + a
            s2[i + 1] = s2[i] + a2
            s3[i + 1] = s3[i] + a2 * a
            s4[i + 1] = s4[i] + a2 * a2
        else:
            s1[i + 1], s2[i + 1] = s1[i], s2[i]
            s3[i + 1], s4[i + 1] = s3[i], s4[i]
    out = [None] * n
    for i in range(k - 1, n):
        j = i - k + 1
        m = cnt[i + 1] - cnt[j]
        if m < 5:
            continue
        m1 = (s1[i + 1] - s1[j]) / m
        m2 = (s2[i + 1] - s2[j]) / m - m1 * m1
        if m2 <= 0:
            continue
        m3 = (s3[i + 1] - s3[j]) / m - 3 * m1 * (s2[i + 1] - s2[j]) / m + 2 * m1 ** 3
        m4 = ((s4[i + 1] - s4[j]) / m - 4 * m1 * (s3[i + 1] - s3[j]) / m
              + 6 * m1 * m1 * (s2[i + 1] - s2[j]) / m - 3 * m1 ** 4)
        sd = math.sqrt(m2)
        out[i] = (m3 / (sd ** 3), m4 / (m2 * m2) - 3.0)
    return out


def _roll_slope(ys, k):
    """滑窗 OLS 斜率, O(n)。"""
    n = len(ys)
    s1 = [0.0] * (n + 1)
    sj = [0.0] * (n + 1)
    for i in range(n):
        a = ys[i]
        s1[i + 1] = s1[i] + a
        sj[i + 1] = sj[i] + i * a
    den = k * (k * k - 1) / 12.0
    out = [None] * n
    for i in range(k - 1, n):
        j = i - k + 1
        sy = s1[i + 1] - s1[j]
        sjy = sj[i + 1] - sj[j]
        mean = sy / k
        num = sjy - j * sy - k * (k - 1) / 2.0 * mean
        out[i] = num / den if den else None
    return out


def _roll_beta(xs, ys, k):
    """滑窗 beta = cov(x,y)/var(y), 成对完整样本, O(n)。"""
    n = len(xs)
    cnt = [0] * (n + 1)
    sx = [0.0] * (n + 1)
    sy = [0.0] * (n + 1)
    syy = [0.0] * (n + 1)
    sxy = [0.0] * (n + 1)
    for i in range(n):
        a, b = xs[i], ys[i]
        ok = (a is not None and b is not None
              and math.isfinite(a) and math.isfinite(b))
        cnt[i + 1] = cnt[i] + (1 if ok else 0)
        if ok:
            sx[i + 1] = sx[i] + a
            sy[i + 1] = sy[i] + b
            syy[i + 1] = syy[i] + b * b
            sxy[i + 1] = sxy[i] + a * b
        else:
            sx[i + 1], sy[i + 1] = sx[i], sy[i]
            syy[i + 1], sxy[i + 1] = syy[i], sxy[i]
    out = [None] * n
    for i in range(k - 1, n):
        j = i - k + 1
        m = cnt[i + 1] - cnt[j]
        if m < 30:
            continue
        ax = sx[i + 1] - sx[j]
        ay = sy[i + 1] - sy[j]
        vy = syy[i + 1] - syy[j] - ay * ay / m
        if vy <= 0:
            continue
        cov = sxy[i + 1] - sxy[j] - ax * ay / m
        out[i] = cov / vy
    return out


def compute_symbol_factors(bars, index_ret_by_date, index_ret20_by_date,
                           flow_rows=None, lhb_rows=None, lhb_start=None,
                           val_rows=None):
    """返回 {date: {factor_key: value}}, 只使用当日及以前的数据。
    滑窗统计使用前缀和 O(1)/日, 避免逐日重新扫描窗口。"""
    n = len(bars)
    if n < 70:
        return {}
    d, o, c, h, l, v, r, logr, atr, macd, signal, rsi, obv = _indicators(bars)
    logc = [math.log(x) if x > 0 else 0.0 for x in c]
    ideal = [index_ret_by_date.get(x) for x in d]

    ret_ = {k: _roll_mean_std(c, k) for k in (5, 10, 20, 60)}
    vol_ = {k: _roll_mean_std(logr, k) for k in (5, 20, 60)}
    dv_ = _roll_mean([None if x is None else min(x, 0.0) ** 2 for x in logr], 20)
    vol5_ = _roll_mean_std(v, 5)
    vol20_ = _roll_mean_std(v, 20)
    amihud_raw = [None if r[j] is None or c[j] <= 0 or v[j] <= 0
                  else abs(r[j]) / (c[j] * v[j] * 100.0) for j in range(n)]
    amihud_ = _roll_mean(amihud_raw, 20)
    dlogv = [None] + [math.log((v[j] + 1.0) / (v[j - 1] + 1.0)) for j in range(1, n)]
    pv_ = _roll_corr(r, dlogv, 20)
    autoc_ = _roll_corr(logr, [None] + logr[:-1], 20)
    cp_raw = [((c[j] - l[j]) / (h[j] - l[j])) if h[j] > l[j] else None for j in range(n)]
    cp5_ = _roll_mean(cp_raw, 5)
    cp20_ = _roll_mean(cp_raw, 20)
    up_sh = [(h[j] - max(o[j], c[j])) / c[j] for j in range(n)]
    lo_sh = [(min(o[j], c[j]) - l[j]) / c[j] for j in range(n)]
    up_sh_ = _roll_mean(up_sh, 20)
    lo_sh_ = _roll_mean(lo_sh, 20)
    posday_ = _roll_mean([1.0 if (r[j] or 0.0) > 0 else 0.0 for j in range(n)], 20)
    gap_raw = [None] + [((o[j] - c[j - 1]) / c[j - 1]) if c[j - 1] > 0 else None
                        for j in range(1, n)]
    gap_ = _roll_mean(gap_raw, 20)
    sl_ = _roll_slope(logc, 20)
    vtrend_ = _roll_slope([math.log(x + 1.0) for x in v], 20)
    sk_ = _roll_skew_kurt(logr, 20)
    beta_ = _roll_beta(r, ideal, 60)
    corr_ = _roll_corr(r, ideal, 60)
    # 技术指标序列(MACD/KDJ/BOLL/WR/CCI/ADX/TRIX/PSY 等)
    rsi6_ = _rsi_series(c, 6)
    k_, d_, j_ = _kdj_series(h, l, c, 9)
    bmid_, bup_, blow_ = _boll_series(c, 20)
    wr_ = _wr_series(h, l, c, 14)
    cci_ = _cci_series(h, l, c, 20)
    pdi_, ndi_, adx_ = _adx_series(h, l, c, 14)
    trix_ = _trix_series(c, 12)
    psy_ = _roll_mean([1.0 if (r[j] or 0.0) > 0 else 0.0 for j in range(n)], 12)
    vma5_ = _roll_mean(v, 5)
    vma20_ = _roll_mean(v, 20)
    ma5_ = [x[1] if x else None for x in ret_[5]]
    ma10_ = [x[1] if x else None for x in ret_[10]]
    ma20_ = [x[1] if x else None for x in ret_[20]]
    ma60_ = [x[1] if x else None for x in ret_[60]]
    macd_fresh_ = _cross_fresh([None if macd[i] is None or signal[i] is None
                                else macd[i] - signal[i] for i in range(n)])
    kdj_fresh_ = _cross_fresh([None if k_[i] is None or d_[i] is None
                               else k_[i] - d_[i] for i in range(n)])
    ma_fresh_ = _cross_fresh([None if ma5_[i] is None or ma20_[i] is None
                              else ma5_[i] - ma20_[i] for i in range(n)])
    vol_fresh_ = _cross_fresh([None if vma5_[i] is None or vma20_[i] is None
                               else vma5_[i] - vma20_[i] for i in range(n)])
    # K线形态 / 走势结构序列
    mf_raw = [(((c[j] - l[j]) - (h[j] - c[j])) / (h[j] - l[j])) * v[j]
              if h[j] > l[j] else 0.0 for j in range(n)]
    tp_raw = [(h[j] + l[j] + c[j]) / 3.0 for j in range(n)]
    tpv_raw = [tp_raw[j] * v[j] for j in range(n)]
    vsum20_ = _roll_sum(v, 20)
    cmf_ = _roll_sum(mf_raw, 20)
    tpv20_ = _roll_sum(tpv_raw, 20)
    upv20_ = _roll_sum([v[j] if (r[j] or 0.0) > 0 else 0.0 for j in range(n)], 20)
    body_ = _roll_mean([((c[j] - o[j]) / (h[j] - l[j])) if h[j] > l[j] else 0.0
                        for j in range(n)], 20)
    intr = [math.log(c[j] / o[j]) if (c[j] > 0 and o[j] > 0) else None
            for j in range(n)]
    intr5_ = _roll_sum(intr, 5)
    intr20_ = _roll_sum(intr, 20)
    up_sh5_ = _roll_mean(up_sh, 5)
    lo_sh5_ = _roll_mean(lo_sh, 5)
    vwr_ = _roll_sum([None if r[j] is None else r[j] * v[j] for j in range(n)], 20)
    # 技术指标补充序列
    bw_ = [None if (bmid_[j] is None or bup_[j] is None or blow_[j] is None
                    or not bmid_[j] or bmid_[j] <= 0)
           else (bup_[j] - blow_[j]) / bmid_[j] for j in range(n)]
    aroon_ = _aroon_osc_series(h, l, 25)
    tlin_ = _roll_corr([x if x > 0 else None for x in logc],
                       [float(j) for j in range(n)], 20)
    # 资金流序列(按交易日对齐; 无数据的日期为 None)
    fmap = {}
    for row in flow_rows or []:
        dt = str(row.get("d") or "")[:10]
        if dt:
            fmap[dt] = row
    fmain = [(_to_float((fmap.get(x) or {}).get("main_pct"))) for x in d]
    fsuper = [(_to_float((fmap.get(x) or {}).get("super_pct"))) for x in d]
    fnet = [(_to_float((fmap.get(x) or {}).get("main"))) for x in d]
    fmain3_ = _roll_mean(fmain, 3)
    fmain5_ = _roll_mean(fmain, 5)
    fmain10_ = _roll_mean(fmain, 10)
    fmain20_ = _roll_mean(fmain, 20)
    fsuper5_ = _roll_mean(fsuper, 5)
    fpersist_ = _roll_mean([None if x is None else (1.0 if x > 0 else 0.0)
                            for x in fnet], 10)
    fcorr_ = _roll_corr(fnet, r, 20)
    # 龙虎榜机构席位(无上榜记录按 0 处理; 数据起点之前为 None)
    if lhb_rows is not None:
        lmap = {row.get("d"): row for row in lhb_rows}
        lnet, lamt, lday = [], [], []
        for x in d:
            if lhb_start and x < lhb_start:
                lnet.append(None)
                lamt.append(None)
                lday.append(None)
                continue
            e = lmap.get(x)
            lnet.append(float(e.get("net") or 0.0) if e else 0.0)
            lamt.append(float(e.get("amount") or 0.0) if e else 0.0)
            lday.append(1.0 if e else 0.0)
        lnet20_ = _roll_sum(lnet, 20)
        lamt20_ = _roll_sum(lamt, 20)
        lday20_ = _roll_sum(lday, 20)
    else:
        lnet20_ = lamt20_ = lday20_ = [None] * n
    # 估值序列(日频)
    if val_rows is not None:
        snap = next((r for r in val_rows if r.get("_snap")), None)
        if snap is not None and c and c[-1] > 0:
            # 仅拿到单点估值快照(东财数据中心不可用): 用日K收盘价比例展开为日频近似序列
            base = _to_float(snap.get("_price")) or c[-1]
            if not base or base <= 0:
                base = c[-1]
            pe0, pb0, cap0 = snap.get("pe"), snap.get("pb"), snap.get("cap")
            vmap = {}
            for i, x in enumerate(d):
                ratio = c[i] / base
                vmap[x] = {"pe": (pe0 * ratio) if pe0 else None,
                           "pb": (pb0 * ratio) if pb0 else None,
                           "ps": None,
                           "cap": (cap0 * ratio) if cap0 else None}
        else:
            vmap = {row.get("d"): row for row in val_rows}
        epv, bpv, spv, pbraw = [], [], [], []
        for x in d:
            vr = vmap.get(x) or {}
            pe, pb, ps = vr.get("pe"), vr.get("pb"), vr.get("ps")
            epv.append(1.0 / pe if pe and pe > 0 else None)
            bpv.append(1.0 / pb if pb and pb > 0 else None)
            spv.append(1.0 / ps if ps and ps > 0 else None)
            pbraw.append(pb if pb and pb > 0 else None)
        epchg_ = [None] * n
        for i in range(20, n):
            if epv[i] is not None and epv[i - 20] is not None:
                epchg_[i] = epv[i] - epv[i - 20]
        pbpct_ = _roll_pct_rank(pbraw, 120)
    else:
        epv = bpv = spv = [None] * n
        epchg_ = pbpct_ = [None] * n
    out = {}

    for i in range(60, n):
        f = {}
        base = c[i]

        # 动量 / 趋势
        f["ret_1"] = r[i]
        for k in (5, 10, 20, 60):
            if i >= k:
                f[f"ret_{k}"] = base / c[i - k] - 1.0
        for k in (5, 10, 20):
            if i >= k + 1:
                f[f"mom_{k}_1"] = c[i - 1] / c[i - k - 1] - 1.0
        for k in (5, 10, 20, 60):
            s = ret_[k][i]
            if s and s[1]:
                f[f"ma_dev_{k}"] = base / s[1] - 1.0
        f["slope_20"] = sl_[i]
        if rsi[i] is not None:
            f["rsi_14"] = (rsi[i] - 50.0) / 50.0
        if macd[i] is not None and signal[i] is not None:
            f["macd_hist"] = (macd[i] - signal[i]) / base
        f["max_ret_20"] = max(r[i - 19:i + 1])
        for k in (20, 60):
            s = vol_[k][i]
            if i >= k and s and s[2] and s[2] > 0:
                f[f"risk_adj_mom_{k}"] = (base / c[i - k] - 1.0) / (s[2] * math.sqrt(k))

        # 波动
        for k in (5, 20, 60):
            s = vol_[k][i]
            if s and s[2]:
                f[f"realvol_{k}"] = s[2] * math.sqrt(TRADING_DAYS)
        if dv_[i]:
            f["downvol_20"] = math.sqrt(dv_[i]) * math.sqrt(TRADING_DAYS)
        if atr[i] is not None:
            f["atr_14"] = atr[i] / base
        f["mdd_60"] = _mdd(c[i - 59:i + 1])
        f["range_20"] = (max(h[i - 19:i + 1]) - min(l[i - 19:i + 1])) / base
        if sk_[i]:
            f["skew_20"], f["kurt_20"] = sk_[i]
        f["autocorr_20"] = autoc_[i]
        s60 = vol_[60][i]
        if s60 and s60[2] and corr_[i] is not None:
            f["idio_vol_60"] = (s60[2] * math.sqrt(TRADING_DAYS)
                                * math.sqrt(max(0.0, 1.0 - corr_[i] ** 2)))

        # 量能 / 流动性
        s5, s20 = vol5_[i], vol20_[i]
        if s5 and s20 and s20[1]:
            f["volratio_5"] = s5[1] / s20[1]
        f["vol_trend_20"] = vtrend_[i]
        if s20 and s20[1] and s20[2] is not None:
            f["vol_cv_20"] = s20[2] / s20[1]
        if amihud_[i] is not None:
            f["amihud_20"] = amihud_[i] * 1e9
        f["pv_corr_20"] = pv_[i]
        if i >= 20 and s20 and s20[1]:
            f["obv_slope_20"] = (obv[i] - obv[i - 20]) / (s20[1] * 20.0)
        if i >= 20 and s20 and s20[1] and s20[1] > 0:
            # 当日量 / 前19日均量(不含当日), 避免当日巨量把均量自身抬高
            prev_v = (s20[1] * 20.0 - v[i]) / 19.0
            if prev_v > 0:
                f["vol_surge_1"] = v[i] / prev_v - 1.0
        if i >= 5 and s5 and s5[1] and s5[1] > 0:
            f["obv_slope_5"] = (obv[i] - obv[i - 5]) / (s5[1] * 5.0)
        f["mfi_14"] = _mfi(o, h, l, c, v, i)

        # 形态
        f["close_pos_5"] = cp5_[i]
        f["close_pos_20"] = cp20_[i]
        f["upper_shadow_20"] = up_sh_[i]
        f["lower_shadow_20"] = lo_sh_[i]
        f["pos_day_ratio_20"] = posday_[i]
        f["gap_20"] = gap_[i]
        # K线形态与走势结构
        if vsum20_[i] and vsum20_[i] > 0:
            f["cmf_20"] = cmf_[i] / vsum20_[i]
            f["amt_up_ratio_20"] = upv20_[i] / vsum20_[i] - 0.5
            if i >= 20 and tpv20_[i] and tpv20_[i] > 0:
                f["vwap_dev_20"] = base / (tpv20_[i] / vsum20_[i]) - 1.0
        f["kline_body_20"] = body_[i]
        if intr5_[i] is not None:
            f["intraday_ret_5"] = intr5_[i]
        if intr20_[i] is not None:
            f["intraday_ret_20"] = intr20_[i]
        f["upper_shadow_5"] = up_sh5_[i]
        f["lower_shadow_5"] = lo_sh5_[i]
        if i >= 19:
            hh20 = max(h[i - 19:i + 1])
            ll20 = min(l[i - 19:i + 1])
            if hh20 > ll20:
                f["donchian_pos_20"] = (base - ll20) / (hh20 - ll20) - 0.5
        if i >= 59:
            hh60 = max(h[i - 59:i + 1])
            if hh60 > 0:
                f["high_60_prox"] = base / hh60 - 1.0
        if i >= 20:
            hh_prev = max(h[i - 20:i])
            if hh_prev > 0:
                f["breakout_20"] = base / hh_prev - 1.0
        if i >= 20 and vsum20_[i] and vsum20_[i] > 0 and vwr_[i] is not None:
            f["vw_ret_20"] = vwr_[i] / vsum20_[i]

        # 市场
        beta = beta_[i]
        f["beta_60"] = beta
        f["corr_60"] = corr_[i]
        if beta is not None and i >= 20:
            idx20 = index_ret20_by_date.get(d[i])
            if idx20 is not None:
                f["resid_mom_20"] = (base / c[i - 20] - 1.0) - beta * idx20

        # 技术指标(含金叉/死叉信号)
        if macd[i] is not None and signal[i] is not None:
            hist = macd[i] - signal[i]
            f["macd_dif"] = macd[i] / base
            f["macd_state"] = 1.0 if hist > 0 else -1.0
            if macd_fresh_[i] is not None:
                f["macd_fresh"] = macd_fresh_[i]
            if i > 0 and macd[i - 1] is not None and signal[i - 1] is not None:
                f["macd_hist_chg"] = (hist - (macd[i - 1] - signal[i - 1])) / base
        if k_[i] is not None and d_[i] is not None and j_[i] is not None:
            f["kdj_k"] = (k_[i] - 50.0) / 50.0
            f["kdj_d"] = (d_[i] - 50.0) / 50.0
            f["kdj_j"] = (j_[i] - 50.0) / 50.0
            f["kdj_state"] = 1.0 if k_[i] > d_[i] else -1.0
            if kdj_fresh_[i] is not None:
                f["kdj_fresh"] = kdj_fresh_[i]
        if (bmid_[i] is not None and bup_[i] is not None
                and blow_[i] is not None and bup_[i] > blow_[i]):
            f["boll_pos"] = (base - bmid_[i]) / (bup_[i] - blow_[i])
            f["boll_break"] = (1.0 if base > bup_[i]
                               else (-1.0 if base < blow_[i] else 0.0))
        if wr_[i] is not None:
            f["wr_14"] = (50.0 - wr_[i]) / 50.0
        if cci_[i] is not None:
            f["cci_20"] = cci_[i] / 100.0
        if adx_[i] is not None:
            f["adx_14"] = adx_[i] / 100.0
        if pdi_[i] is not None and ndi_[i] is not None:
            f["di_diff_14"] = (pdi_[i] - ndi_[i]) / 100.0
        if trix_[i] is not None:
            f["trix_12"] = trix_[i] * 100.0
        if psy_[i] is not None:
            f["psy_12"] = psy_[i] - 0.5
        if rsi6_[i] is not None:
            f["rsi_6"] = (rsi6_[i] - 50.0) / 50.0
        m5, m10, m20, m60 = ma5_[i], ma10_[i], ma20_[i], ma60_[i]
        if m5 and m20:
            f["ma_cross_5_20"] = m5 / m20 - 1.0
            f["ma_state_5_20"] = 1.0 if m5 > m20 else -1.0
            if ma_fresh_[i] is not None:
                f["ma_fresh"] = ma_fresh_[i]
        if m10 and m60:
            f["ma_cross_10_60"] = m10 / m60 - 1.0
        f["bias_6"] = base / (sum(c[i - 5:i + 1]) / 6.0) - 1.0
        if vma5_[i] and vma20_[i]:
            f["vol_ma_cross"] = vma5_[i] / vma20_[i] - 1.0
            if vol_fresh_[i] is not None:
                f["vol_fresh"] = vol_fresh_[i]
        # 技术指标补充: 布林带宽 / Aroon / RSI与ADX斜率 / 均线排列与斜率 / 趋势线性度
        if bw_[i] is not None:
            f["boll_bw_20"] = bw_[i]
            if i >= 20 and bw_[i - 20]:
                f["boll_bw_chg_20"] = bw_[i] / bw_[i - 20] - 1.0
        if aroon_[i] is not None:
            f["aroon_osc_25"] = aroon_[i]
        if rsi[i] is not None and i >= 5 and rsi[i - 5] is not None:
            f["rsi14_slope_5"] = (rsi[i] - rsi[i - 5]) / 50.0
        if adx_[i] is not None and i >= 5 and adx_[i - 5] is not None:
            f["adx_slope_5"] = (adx_[i] - adx_[i - 5]) / 100.0
        if m5 and m10 and m20 and m60:
            cnt = ((1 if m5 > m10 else 0) + (1 if m10 > m20 else 0)
                   + (1 if m20 > m60 else 0))
            f["ma_align"] = (cnt - 1.5) / 1.5
        if m20 and i >= 5 and ma20_[i - 5]:
            f["ma20_slope_5"] = m20 / ma20_[i - 5] - 1.0
        if tlin_[i] is not None:
            f["trend_lin_20"] = tlin_[i]
        if (macd[i] is not None and signal[i] is not None and i >= 5
                and macd[i - 5] is not None and signal[i - 5] is not None):
            f["macd_hist_slope_5"] = (((macd[i] - signal[i])
                                       - (macd[i - 5] - signal[i - 5])) / base)

        # 资金流(主力=大单+超大单; 东财口径)
        if fmain[i] is not None:
            f["flow_main_1"] = fmain[i] / 100.0
        if fmain5_[i] is not None:
            f["flow_main_5"] = fmain5_[i] / 100.0
        if fmain20_[i] is not None:
            f["flow_main_20"] = fmain20_[i] / 100.0
        if fsuper5_[i] is not None:
            f["flow_super_5"] = fsuper5_[i] / 100.0
        if fpersist_[i] is not None:
            f["flow_persist_10"] = fpersist_[i] - 0.5
        if fmain3_[i] is not None and fmain10_[i] is not None:
            f["flow_accel"] = (fmain3_[i] - fmain10_[i]) / 100.0
        if fmain5_[i] is not None and i >= 5 and c[i - 5] > 0:
            r5 = base / c[i - 5] - 1.0
            f["flow_divergence"] = (fmain5_[i] / 100.0) * (1.0 if r5 <= 0 else -1.0)
        if fcorr_[i] is not None:
            f["flow_corr_20"] = fcorr_[i]
        if lnet20_[i] is not None:
            if lamt20_[i] and lamt20_[i] > 0:
                f["lhb_net_20"] = 100.0 * lnet20_[i] / lamt20_[i]
            else:
                f["lhb_net_20"] = 0.0
        if lday20_[i] is not None:
            f["lhb_days_20"] = lday20_[i] / 20.0
        if epv[i] is not None:
            f["ep_ttm"] = epv[i]
        if bpv[i] is not None:
            f["bp_mrq"] = bpv[i]
        if spv[i] is not None:
            f["sp_ttm"] = spv[i]
        if epchg_[i] is not None:
            f["ep_chg_20"] = epchg_[i]
        if pbpct_[i] is not None:
            f["pb_pct_120"] = pbpct_[i] - 0.5

        out[d[i]] = {k: v for k, v in f.items()
                     if v is not None and math.isfinite(v)}
    return out


def _index_maps(index_bars):
    ret = {}
    ret20 = {}
    c = [b[2] for b in index_bars]
    d = [b[0] for b in index_bars]
    for i in range(1, len(c)):
        if c[i - 1] > 0:
            ret[d[i]] = c[i] / c[i - 1] - 1.0
        if i >= 20 and c[i - 20] > 0:
            ret20[d[i]] = c[i] / c[i - 20] - 1.0
    return ret, ret20


class Panel:
    __slots__ = ("dates", "symbols", "values", "forward", "volumes", "gaps",
                 "sizes", "industries", "neutralize", "use_industry",
                 "ranks", "fwd_rank")

    def __init__(self, dates, symbols, values, forward, volumes, gaps=None,
                 sizes=None, industries=None):
        self.dates = dates
        self.symbols = symbols
        self.values = values
        self.forward = forward
        self.volumes = volumes
        self.gaps = gaps
        self.sizes = sizes
        self.industries = industries
        self.neutralize = False
        self.use_industry = False
        self.ranks = None
        self.fwd_rank = None


def build_panel(bars_by_symbol, index_bars, lookback=250, horizon=1,
                entry_lag=1, return_mode="open_to_close",
                progress_cb=None, cancel_event=None, size_map=None,
                industry_map=None, flow_map=None, lhb_map=None,
                lhb_start=None, val_map=None):
    index_ret, index_ret20 = _index_maps(index_bars)
    if index_bars:
        all_dates = sorted({b[0] for b in index_bars})
    else:
        all_dates = sorted({b[0] for rows in bars_by_symbol.values() for b in rows})
    dates = all_dates[-lookback:] if lookback and lookback > 0 else all_dates
    di_map = {d: i for i, d in enumerate(dates)}
    symbols = [s for s in bars_by_symbol if bars_by_symbol[s]]
    S = len(symbols)
    D = len(dates)
    values = {k: array("d", [NAN]) * (D * S) for k in FACTOR_KEYS}
    forward = array("d", [NAN]) * (D * S)
    volumes = array("d", [NAN]) * (D * S)
    gaps = array("d", [NAN]) * (D * S)
    sizes = array("d", [NAN]) * (D * S) if size_map else None

    for si, sym in enumerate(symbols):
        _check(cancel_event)
        bars = bars_by_symbol[sym]
        series = compute_symbol_factors(
            bars, index_ret, index_ret20,
            (flow_map or {}).get(sym),
            (lambda e: None if e is None else
             ([{"d": dt, **v} for dt, v in sorted(e.items())]
              if isinstance(e, dict) else e))((lhb_map or {}).get(sym)),
            lhb_start,
            (val_map or {}).get(sym))
        by_date = {b[0]: b for b in bars}
        base_cap = (size_map or {}).get(sym)
        last_close = bars[-1][2] if bars else None
        for di, date in enumerate(dates):
            off = di * S + si
            row = series.get(date)
            if row:
                for key, val in row.items():
                    values[key][off] = val
            bar = by_date.get(date)
            if bar is not None and bar[5] is not None:
                volumes[off] = bar[5]
            if (sizes is not None and base_cap and last_close
                    and bar is not None and bar[2]):
                # 市值代理: 当前市值 × 当日收盘/最新收盘(近似股本不变)
                sizes[off] = base_cap * bar[2] / last_close
            fwd = _forward_return_dates(by_date, dates, di, horizon,
                                        entry_lag, return_mode)
            gap = _entry_gap(by_date, dates, di, entry_lag)
            if gap is not None:
                gaps[off] = gap
            # A股/ETF 次日开盘即涨停时无法买入, 不计入前瞻收益/IC
            if fwd is not None and gap is not None and sym.startswith(("sh", "sz", "bj")):
                if gap >= _price_limit(sym) / 100.0 - 0.005:
                    fwd = None
            if fwd is not None:
                forward[off] = fwd
        if (si + 1) % 20 == 0 or si + 1 == S:
            _emit(progress_cb, "panel", si + 1, S, f"计算因子 {si + 1}/{S}")
    return Panel(dates, symbols, values, forward, volumes, gaps, sizes,
                 [ (industry_map or {}).get(s) for s in symbols ] if industry_map else None)


def _resid_on_base(vals, base):
    """把 vals 对 base 做最小二乘残差(仅用两者都有效的样本), 用于规模中性化。"""
    n = 0
    sb = sx = sbb = sxb = 0.0
    for v, b in zip(vals, base):
        if v is not None and b is not None:
            n += 1
            sb += b
            sx += v
            sbb += b * b
            sxb += b * v
    if n < 5:
        return vals
    mb = sb / n
    mx = sx / n
    var = sbb - sb * sb / n
    if var <= 1e-12:
        return vals
    slope = (sxb - sb * sx / n) / var
    out = list(vals)
    for i, (v, b) in enumerate(zip(vals, base)):
        if v is not None and b is not None:
            out[i] = v - (mx + slope * (b - mb))
    return out


def _is_etf_symbol(sym):
    c = str(sym or "")
    return c.startswith(("sh15", "sh16", "sh18", "sh50", "sh51", "sh52",
                         "sh56", "sh58", "sz15", "sz16", "sz18"))


def _group_rank(vals, groups, min_n=4):
    """行业内分位排名(0~1); 组内样本过少或无行业的股票保持全市场分位。
    组内分位与全市场分位同尺度, 部分覆盖时也能安全混用。"""
    out = list(vals)
    idx = {}
    for i, (v, g) in enumerate(zip(vals, groups)):
        if v is not None and g:
            idx.setdefault(g, []).append(i)
    for _g, ids in idx.items():
        if len(ids) < min_n:
            continue
        sub = [vals[i] for i in ids]
        rk = _percentile_rank(sub)
        for i, r in zip(ids, rk):
            if r is not None:
                out[i] = r
    return out


def build_rank_panel(panel, progress_cb=None, cancel_event=None):
    """一次性构建日期×股票的横截面分位排名, 供 IC/去重/打分复用。
    panel.neutralize=True 时先剔除市值暴露(因子分位对规模分位回归取残差)。"""
    if panel.ranks is not None:
        return panel.ranks
    S = len(panel.symbols)
    D = len(panel.dates)
    neutralize = bool(getattr(panel, "neutralize", False) and panel.sizes is not None)
    use_industry = bool(getattr(panel, "use_industry", False) and panel.industries)
    ranks = {k: array("d", [NAN]) * (D * S) for k in FACTOR_KEYS}
    fwd_rank = array("d", [NAN]) * (D * S)
    for di in range(D):
        _check(cancel_event)
        off = di * S
        fr = _percentile_rank([panel.forward[off + si] for si in range(S)])
        size_rank = (_percentile_rank([panel.sizes[off + si] for si in range(S)])
                     if neutralize else None)
        for si, r in enumerate(fr):
            if r is not None:
                fwd_rank[off + si] = r
        for key in FACTOR_KEYS:
            rk = _percentile_rank([panel.values[key][off + si] for si in range(S)])
            if size_rank is not None:
                rk = _percentile_rank(_resid_on_base(rk, size_rank))
            if use_industry:
                rk = _group_rank(rk, panel.industries)
            arr = ranks[key]
            for si, r in enumerate(rk):
                if r is not None:
                    arr[off + si] = r
        if (di + 1) % 20 == 0 or di + 1 == D:
            _emit(progress_cb, "ranks", di + 1, D, f"横截面排名 {di + 1}/{D}")
    panel.ranks = ranks
    panel.fwd_rank = fwd_rank
    return ranks


# ---------------------------------------------------------------------------
# IC / 权重 / 样本外
# ---------------------------------------------------------------------------

def compute_ic(panel, factor_keys=None, date_indices=None, min_names=20, horizon=1):
    keys = factor_keys or FACTOR_KEYS
    S = len(panel.symbols)
    D = len(panel.dates)
    if date_indices is None:
        date_indices = list(range(D))
    if horizon > 1:
        date_indices = date_indices[::horizon]
    ranks = build_rank_panel(panel)
    fwd_rank = panel.fwd_rank
    stats = {k: {"ics": [], "pairs": 0, "by_date": {}} for k in keys}
    used = []
    for di in date_indices:
        off = di * S
        fwd = [fwd_rank[off + si] for si in range(S)]
        if sum(1 for x in fwd if math.isfinite(x)) < min_names:
            continue
        used.append(di)
        for key in keys:
            arr = ranks[key]
            ic, n = _rank_ic_at(arr, fwd, off, S, min_names)
            if ic is not None:
                stats[key]["ics"].append((di, ic))
                stats[key]["pairs"] += n
                stats[key]["by_date"][di] = n
    return stats, used


def analyze_volume(panel, horizon=1, min_n=200):
    """回测 当日量/前2日量 对次日收益的区分度: 分桶 + 阈值扫描 + 日度RankIC。"""
    S = len(panel.symbols)
    D = len(panel.dates)
    date_indices = list(range(D))
    if horizon > 1:
        date_indices = date_indices[::horizon]
    by_date = []
    all_pairs = []
    for di in date_indices:
        if di < 2:
            continue
        off, off2 = di * S, (di - 2) * S
        rows = []
        for si in range(S):
            v0 = panel.volumes[off + si]
            v2 = panel.volumes[off2 + si]
            fwd = panel.forward[off + si]
            if (math.isfinite(v0) and math.isfinite(v2) and v2 > 0
                    and math.isfinite(fwd)):
                rows.append((v0 / v2, fwd))
        if len(rows) >= 20:
            by_date.append((di, rows))
            all_pairs.extend(rows)
    if len(all_pairs) < min_n:
        return {"n_dates": 0, "n_pairs": len(all_pairs), "mean_ic": None,
                "icir": None, "t": None, "baseline": None, "hit": None,
                "buckets": [], "thresholds": [], "best": None}
    ics = []
    for _di, rows in by_date:
        ic = _spearman([r for r, _f in rows], [f for _r, f in rows])
        if ic is not None:
            ics.append(ic)
    mean_ic = _mean(ics)
    std_ic = _std(ics)
    icir = mean_ic / std_ic if (mean_ic is not None and std_ic and std_ic > 0) else None
    t_ic = (mean_ic / (std_ic / math.sqrt(len(ics)))
            if (mean_ic is not None and std_ic and std_ic > 0 and ics) else None)
    rets = [f for _r, f in all_pairs]
    baseline = _mean(rets)
    base_hit = sum(1 for x in rets if x > 0) / float(len(rets))
    buckets = [(0.0, 0.5), (0.5, 0.8), (0.8, 1.0), (1.0, 1.2),
               (1.2, 1.5), (1.5, 2.0), (2.0, 3.0), (3.0, float("inf"))]
    bucket_rows = []
    for lo, hi in buckets:
        vals = [f for r, f in all_pairs if lo <= r < hi]
        if not vals:
            bucket_rows.append({"range": f"{lo:g}~{hi:g}" if hi != float("inf") else f"≥{lo:g}",
                                "n": 0, "mean": None, "hit": None,
                                "excess": None, "t": None})
            continue
        m = _mean(vals)
        sd = _std(vals)
        bucket_rows.append({
            "range": f"{lo:g}~{hi:g}" if hi != float("inf") else f"≥{lo:g}",
            "n": len(vals), "mean": m,
            "hit": sum(1 for x in vals if x > 0) / len(vals),
            "excess": (m - baseline) if (m is not None and baseline is not None) else None,
            "t": (m / (sd / math.sqrt(len(vals)))
                  if (m is not None and sd and sd > 0) else None),
        })
    thresholds = [1.0, 1.2, 1.5, 2.0, 2.5, 3.0, 4.0, 5.0]
    threshold_rows = []
    for th in thresholds:
        vals = [f for r, f in all_pairs if r >= th]
        if not vals:
            continue
        m = _mean(vals)
        sd = _std(vals)
        threshold_rows.append({
            "threshold": th, "n": len(vals), "mean": m,
            "hit": sum(1 for x in vals if x > 0) / len(vals),
            "excess": (m - baseline) if (m is not None and baseline is not None) else None,
            "t": (m / (sd / math.sqrt(len(vals)))
                  if (m is not None and sd and sd > 0) else None),
        })
    candidates = [x for x in threshold_rows
                  if x["n"] >= min_n and x["excess"] is not None and x["excess"] > 0]
    best = max(candidates, key=lambda x: x["t"] or 0) if candidates else None
    return {
        "n_dates": len(by_date), "n_pairs": len(all_pairs),
        "mean_ic": mean_ic, "icir": icir, "t": t_ic,
        "baseline": baseline, "hit": base_hit,
        "buckets": bucket_rows, "thresholds": threshold_rows, "best": best,
    }


def _subset_ic_stats(stats, date_set):
    out = {}
    for key, d in stats.items():
        ics = [(di, ic) for di, ic in d["ics"] if di in date_set]
        by_date = {di: n for di, n in d["by_date"].items() if di in date_set}
        out[key] = {"ics": ics, "pairs": sum(by_date.values()), "by_date": by_date}
    return out


def summarize_ic(stats, num_dates, num_symbols, half_life=60.0):
    rows = {}
    denom = max(1, num_dates) * max(1, num_symbols)
    for key, d in stats.items():
        pairs = d["ics"]
        ics = [ic for _, ic in pairs]
        n = len(ics)
        mean = _mean(ics)
        std = _std(ics)
        icir = mean / std if (mean is not None and std and std > 0) else None
        t_ols = mean / (std / math.sqrt(n)) if (mean is not None and std and std > 0 and n) else None
        t = _hac_t(ics) if n >= 6 else t_ols
        pos = sum(1 for x in ics if x > 0) / n if n else None
        consistency = max(pos, 1.0 - pos) if pos is not None else None

        # 近期 IC 加权: 越近的日期权重越高, 用于适配风格切换
        ew_mean = ew_std = ew_icir = None
        if pairs:
            last_di = max(di for di, _ in pairs)
            wsum = 0.0
            wmean = 0.0
            for di, ic in pairs:
                w = 0.5 ** ((last_di - di) / max(1.0, half_life))
                wsum += w
                wmean += w * ic
            if wsum > 0:
                wmean /= wsum
                wvar = sum(0.5 ** ((last_di - di) / max(1.0, half_life))
                           * (ic - wmean) ** 2 for di, ic in pairs) / wsum
                ew_mean = wmean
                ew_std = math.sqrt(wvar) if wvar > 0 else 0.0
                ew_icir = ew_mean / ew_std if ew_std and ew_std > 0 else None
        recent = ics[-20:]
        rows[key] = {
            "ics": ics, "by_date": d["by_date"], "n_dates": n,
            "mean_ic": mean, "std_ic": std, "icir": icir, "t": t, "t_ols": t_ols,
            "pos_rate": pos, "consistency": consistency,
            "ew_mean_ic": ew_mean, "ew_icir": ew_icir,
            "recent_mean_ic": _mean(recent) if recent else None,
            "win_rate": pos,
            "coverage": d["pairs"] / denom,
        }
    return rows


def _rank_series_corr(panel, k1, k2, sample_dates, S):
    rank1 = panel.ranks[k1]
    rank2 = panel.ranks[k2]
    n = 0
    sx = sy = sxx = syy = sxy = 0.0
    for di in sample_dates:
        off = di * S
        for si in range(S):
            a = rank1[off + si]
            b = rank2[off + si]
            if math.isfinite(a) and math.isfinite(b):
                n += 1
                sx += a
                sy += b
                sxx += a * a
                syy += b * b
                sxy += a * b
    if n < 10:
        return None
    cov = sxy - sx * sy / n
    vx = sxx - sx * sx / n
    vy = syy - sy * sy / n
    if vx <= 0 or vy <= 0:
        return None
    return cov / math.sqrt(vx * vy)


def _cap_weights(weights, cap=0.35):
    """单因子绝对权重上限, 超出部分按比例分给其余因子(防止单因子主导)。"""
    w = dict(weights)
    for _ in range(8):
        over = {k: v for k, v in w.items() if abs(v) > cap + 1e-12}
        if not over:
            break
        excess = sum(abs(v) - cap for v in over.values())
        for k in over:
            w[k] = math.copysign(cap, w[k])
        rest = {k: v for k, v in w.items() if k not in over}
        rest_sum = sum(abs(v) for v in rest.values())
        if rest_sum <= 0:
            break
        for k, v in rest.items():
            w[k] = v + math.copysign(excess * abs(v) / rest_sum, v)
    total = sum(abs(v) for v in w.values())
    return {k: v / total for k, v in w.items()} if total > 0 else w


def ensemble_weights(panel, stats, ic_dates, windows=(120, 180, 250), **kwargs):
    """多回看窗口因子集成: 各窗口独立选因子后按窗口长度加权平均。

    单窗口选权对样本区间敏感; 多窗口集成能降低某一轮行情/某段样本的偶然性。
    """
    parts = []
    for w in windows:
        sub = ic_dates[-w:] if len(ic_dates) > w else list(ic_dates)
        if len(sub) < max(30, min(60, w // 2)):
            continue
        st = summarize_ic(_subset_ic_stats(stats, set(sub)),
                          len(sub), len(panel.symbols))
        wt, meta = select_weights(panel, st, sub, **kwargs)
        if wt:
            parts.append((len(sub), wt, meta))
    if not parts:
        st = summarize_ic(stats, len(ic_dates), len(panel.symbols))
        return select_weights(panel, st, ic_dates, **kwargs)
    acc = {}
    total_n = 0
    base_n, _, base_meta = max(parts, key=lambda x: x[0])
    base_meta = dict(base_meta or {})
    for n, wt, _meta in parts:
        for key, v in wt.items():
            acc[key] = acc.get(key, 0.0) + n * v
        total_n += n
    out = {k: v / total_n for k, v in acc.items()}
    out = _cap_weights(out, cap=0.35)
    for key, v in out.items():
        if key in base_meta:
            base_meta[key] = dict(base_meta[key])
            base_meta[key]["weight"] = v
            base_meta[key]["reason"] = "多窗口集成"
        else:
            base_meta[key] = {"sign": 1.0 if v > 0 else -1.0,
                              "strength": abs(v), "weight": v,
                              "reason": "多窗口集成"}
    for key in list(base_meta):
        if key.startswith("__"):
            continue
        if key not in out:
            base_meta[key] = dict(base_meta.get(key) or {})
            base_meta[key]["weight"] = 0.0
            if not base_meta[key].get("reason"):
                base_meta[key]["reason"] = "多窗口未入选"
    base_meta["__ensemble__"] = list(windows)
    return out, base_meta


def _segment_stability(st, date_indices, blocks=3, min_blocks=2, min_ic=0.005):
    """把 IC 序列按日期分段, 看因子方向是否在各段都成立(持续稳定)。"""
    ics = st.get("ics") or []
    if not ics:
        return 0.0, False
    dates = sorted((st.get("by_date") or {}).keys())
    if len(dates) == len(ics):
        pairs = list(zip(dates, ics))
    else:
        pairs = list(zip(date_indices[-len(ics):], ics))
    lo = min(di for di, _ in pairs)
    hi = max(di for di, _ in pairs)
    span = max(1, hi - lo + 1)
    means = []
    for b in range(blocks):
        a = lo + span * b // blocks
        z = lo + span * (b + 1) // blocks
        vals = [ic for di, ic in pairs if a <= di < z]
        if vals:
            means.append(sum(vals) / len(vals))
    if len(means) < blocks:
        return 0.0, False
    total = sum(means)
    if total == 0:
        return 0.0, False
    sgn = 1 if total > 0 else -1
    agree = sum(1 for m in means if m * sgn > 0 and abs(m) >= min_ic)
    return agree / float(blocks), agree >= min_blocks


def _rank_turnover(panel, key, dates, S):
    """因子横截面分位的日均换手(0~1); 越低越稳定。

    dates 可能是稀疏采样日, 这里展开成覆盖同一区间的连续交易日再算日均,
    避免用采样间隔把换手低估。
    """
    ranks = panel.ranks.get(key)
    if ranks is None or not dates:
        return 0.0
    lo, hi = min(dates), max(dates)
    if hi - lo > 120:
        lo = hi - 120
    vals = []
    for di in range(lo + 1, hi + 1):
        o0, o1 = (di - 1) * S, di * S
        tot = 0.0
        n = 0
        for si in range(S):
            a, b = ranks[o0 + si], ranks[o1 + si]
            if math.isfinite(a) and math.isfinite(b):
                tot += abs(a - b)
                n += 1
        if n >= 10:
            vals.append(tot / n)
    return _mean(vals) or 0.0


def _greedy_select(panel, eligible, dates, S, max_factors=8,
                   min_gain=0.0015, turnover_penalty=0.01, max_per_cat=3):
    """按组合 RankIC 增量做前向贪心选择: 只保留真正提升组合 IC 的因子。
    目标 = 组合 RankIC - 惩罚×因子换手, 避免选出高频翻转的高成本因子。"""
    if not eligible or not dates:
        return []
    ranks = panel.ranks
    fwd = panel.forward

    def comp_ic(items):
        tw = sum(x[2] for x in items)
        if tw <= 0:
            return None
        ws = [(k, s * st / tw) for k, s, st in items]
        min_cov = max(1, len(ws) // 2)
        ics = []
        for di in dates:
            off = di * S
            xs, ys = [], []
            for si in range(S):
                y = fwd[off + si]
                if not math.isfinite(y):
                    continue
                tot = aw = 0.0
                cov = 0
                for key, w in ws:
                    rk = ranks[key][off + si]
                    if math.isfinite(rk):
                        tot += w * (rk - 0.5)
                        aw += abs(w)
                        cov += 1
                if cov >= min_cov and aw > 0:
                    xs.append(tot / aw)
                    ys.append(y)
            if len(xs) >= 20:
                ic = _spearman(xs, ys)
                if ic is not None:
                    ics.append(ic)
        return _mean(ics)

    selected = []
    best_ic = 0.0
    remaining = list(eligible)
    turn = {c[0]: _rank_turnover(panel, c[0], dates, S) for c in eligible}
    while remaining and len(selected) < max_factors:
        best = None
        best_val = best_ic
        cat_count = {}
        for key, _s, _st in selected:
            cat = FACTOR_DEFS[key][1]
            cat_count[cat] = cat_count.get(cat, 0) + 1
        for cand in remaining:
            cat = FACTOR_DEFS[cand[0]][1]
            if cat_count.get(cat, 0) >= max_per_cat:
                continue
            ic = comp_ic(selected + [cand])
            if ic is None:
                continue
            adj = ic - turnover_penalty * turn.get(cand[0], 0.0)
            if adj > best_val + min_gain:
                best_val, best = adj, cand
        if best is None:
            if not selected:
                # 至少保留一个正增量因子, 避免整轮无候选
                cands = []
                for cand in remaining:
                    ic = comp_ic([cand])
                    if ic is None:
                        continue
                    adj = ic - turnover_penalty * turn.get(cand[0], 0.0)
                    if adj > 0:
                        cands.append((adj, cand))
                if cands:
                    selected.append(max(cands, key=lambda x: x[0])[1])
            break
        selected.append(best)
        remaining.remove(best)
        best_ic = best_val
    return selected


def _bh_qvalues(stats):
    """Benjamini-Hochberg FDR 校正: {key: q}。t 值用正态近似转双侧 p。"""
    ps = {}
    for key, st in stats.items():
        t = st.get("t")
        if t is None or not math.isfinite(t):
            continue
        ps[key] = math.erfc(abs(t) / math.sqrt(2.0))
    m = len(ps)
    if not m:
        return {}
    ordered = sorted(ps.items(), key=lambda kv: kv[1])
    q = {}
    prev = 1.0
    for rank in range(m, 0, -1):
        key, p = ordered[rank - 1]
        val = min(prev, p * m / rank)
        q[key] = min(1.0, val)
        prev = q[key]
    return q


def select_weights(panel, stats, date_indices, min_coverage=0.5,
                   min_abs_ic=0.01, min_t=None, min_consistency=0.55,
                   corr_cap=0.85, sign_map=None, cancel_event=None,
                   use_fdr=True, fdr_q=0.20, cluster_corr=0.80,
                   fold_map=None, equal_blend=0.20):
    S = len(panel.symbols)
    # 5 日周期 + 短回看时有效 IC 日期天然较少, 门槛随之放宽, 但不低于 8 天
    min_dates = min(20, max(8, len(date_indices) // 2))
    # 因子数量较多时同时检验, 样本越长越应提高 t 门槛以控制假阳性
    t_gate = min_t if min_t is not None else (2.0 if len(date_indices) >= 60 else 1.5)

    qv = _bh_qvalues(stats) if use_fdr else {}

    def collect(gate, require_fdr=False):
        elig = []
        rs = {}
        for key, st in stats.items():
            why = None
            seg_score = 1.0
            fold_score = 1.0
            ref_mean = (st["ew_mean_ic"] if st.get("ew_mean_ic") is not None
                        else st["mean_ic"])
            ref_icir = st["ew_icir"] if st.get("ew_icir") is not None else st["icir"]
            if st["n_dates"] < min_dates:
                why = "有效IC天数不足"
            elif st["coverage"] < (0.30 if FACTOR_DEFS[key][1] == "flow"
                                   else min_coverage):
                why = "覆盖率不足"
            elif ref_mean is None:
                why = "无有效IC"
            elif abs(ref_mean) < min_abs_ic:
                why = "|IC|过低"
            elif st["t"] is None or abs(st["t"]) < gate:
                why = "t值不显著"
            elif require_fdr and qv.get(key, 1.0) > fdr_q:
                why = "FDR不显著"
            elif st["consistency"] is None or st["consistency"] < min_consistency:
                why = "方向不稳定"
            elif (st.get("recent_mean_ic") is not None and ref_mean is not None
                  and abs(st["recent_mean_ic"]) >= 0.01
                  and (st["recent_mean_ic"] > 0) != (ref_mean > 0)):
                why = "近期变号"
            else:
                prior, _thesis = FACTOR_PRIOR.get(key, (0, ""))
                if (prior and ref_mean is not None
                        and (ref_mean > 0) != (prior > 0)
                        and abs(st["t"] or 0) < 2.5):
                    why = "与逻辑先验冲突"
                else:
                    seg_score, seg_ok = _segment_stability(st, date_indices)
                    if len(date_indices) >= 20 and not seg_ok:
                        why = "分段不稳定"
                    elif (fold_map is not None and key in fold_map
                          and fold_map[key] < 0.5):
                        why = "折间方向不稳定"
                    elif sign_map is not None and key in sign_map and not sign_map[key]:
                        why = "样本外变号"
                    elif fold_map is not None and key in fold_map:
                        fold_score = 0.6 + 0.4 * fold_map[key]
            if why:
                rs[key] = why
                continue
            sign = 1.0 if ref_mean > 0 else -1.0
            # t 值不足 2 的因子按比例降权, 避免弱信号占同样权重
            t_shrink = min(1.0, abs(st["t"] or 0.0) / 2.0)
            prior, _thesis = FACTOR_PRIOR.get(key, (0, ""))
            if prior and ref_mean is not None and (ref_mean > 0) == (prior > 0):
                logic_boost = 1.1
            elif prior:
                logic_boost = 0.8
            else:
                logic_boost = 1.0
            strength = (max(0.01, abs(ref_icir or 0.0))
                        * math.sqrt(max(0.0, st["coverage"]))
                        * st["n_dates"] / (st["n_dates"] + 20.0)
                        * t_shrink * (0.5 + 0.5 * seg_score)
                        * logic_boost * fold_score)
            elig.append((key, sign, strength))
        elig.sort(key=lambda x: x[2], reverse=True)
        return elig, rs

    # 严格门槛下没有足够因子时逐级放宽, 保证模型不会因一次检验而完全空仓
    eligible, reasons = [], {}
    used_gate = t_gate
    used_fdr = False
    attempts = ([(t_gate, True), (t_gate, False), (1.5, False), (1.2, False)]
                if use_fdr else
                [(t_gate, False), (1.5, False), (1.2, False)])
    for gate, req in attempts:
        eligible, reasons = collect(gate, req)
        used_gate = gate
        used_fdr = req
        if len(eligible) >= 2:
            break

    sample_dates = date_indices[::max(1, len(date_indices) // 20)] or date_indices
    build_rank_panel(panel)

    # 相关性聚类: 同一簇只保留强度最高的因子, 减少 MACD/KDJ/RSI 等同源冗余
    if eligible and cluster_corr and cluster_corr > 0:
        pruned = []
        for cand in eligible:
            key = cand[0]
            dup = None
            for keep in pruned:
                c = _rank_series_corr(panel, key, keep[0], sample_dates, S)
                if c is not None and abs(c) >= cluster_corr:
                    dup = keep[0]
                    break
            if dup:
                reasons[key] = f"与{dup}高度相关"
                continue
            pruned.append(cand)
        eligible = pruned

    # 前向贪心: 只看对组合 RankIC 有增量贡献的因子, 避免"单因子显著但冗余"
    max_f = 8 if len(date_indices) >= 120 else (6 if len(date_indices) >= 60 else 4)
    selected = _greedy_select(panel, eligible, sample_dates, S, max_factors=max_f)
    chosen = set(k for k, _s, _st in selected)
    kept = []
    meta = {}
    for key, sign, strength in selected:
        corr_load = 0.0
        for k2 in chosen:
            if k2 == key:
                continue
            c = _rank_series_corr(panel, key, k2, sample_dates, S)
            if c is not None:
                corr_load += abs(c)
        adj = strength / math.sqrt(1.0 + corr_load)
        kept.append((key, sign, adj))
        meta[key] = {"sign": sign, "strength": strength,
                     "adj_strength": adj, "corr_load": corr_load,
                     "turnover": _rank_turnover(panel, key, sample_dates, S)}

    total = sum(x[2] for x in kept)
    weights = {}
    for key in stats:
        if key not in meta:
            meta[key] = {"sign": 0.0, "strength": 0.0, "weight": 0.0,
                         "reason": reasons.get(key, "组合增量IC不足")}
    if total > 0:
        weights = {key: sign * strength / total for key, sign, strength in kept}
        weights = _cap_weights(weights, cap=0.35)
        # 向等权收缩, 降低小样本下权重估计误差(保留方向)
        if len(weights) >= 2 and equal_blend > 0:
            eq = 1.0 / len(weights)
            weights = {k: ((1.0 - equal_blend) * w
                           + equal_blend * math.copysign(eq, w))
                       for k, w in weights.items()}
        for key, w in weights.items():
            meta[key]["weight"] = w
            meta[key]["reason"] = "入选"
    meta["__gate__"] = used_gate
    meta["__gate_requested__"] = t_gate
    meta["__fdr__"] = used_fdr
    meta["__fdr_q__"] = fdr_q
    for key, mv in meta.items():
        if not key.startswith("__") and isinstance(mv, dict):
            mv["fdr"] = qv.get(key)
    return weights, meta


def _summarize_ic_values(ics, num_dates):
    vals = [x for x in ics if x is not None and math.isfinite(x)]
    n = len(vals)
    if not n:
        return {"n_dates": 0, "mean_ic": None, "std_ic": None,
                "icir": None, "t": None}
    mean = sum(vals) / n
    std = _std(vals)
    icir = mean / std if std and std > 0 else None
    t = _hac_t(vals) if n >= 6 else (
        mean / (std / math.sqrt(n)) if std and std > 0 else None)
    return {"n_dates": n, "mean_ic": mean, "std_ic": std,
            "icir": icir, "t": t, "dates": num_dates}


def _composite(ranks, weights, off, si, min_cov=None):
    """加权分位合成, 并按可用因子总权重归一化, 避免缺失因子把分数拉向中位。"""
    total = 0.0
    abs_w = 0.0
    cov = 0
    for key, w in weights.items():
        rk = ranks[key][off + si]
        if math.isfinite(rk):
            total += w * (rk - 0.5)
            abs_w += abs(w)
            cov += 1
    if min_cov is not None and cov < min_cov:
        return None, cov
    if abs_w <= 0:
        return None, cov
    return total / abs_w, cov


def _eval_weights(panel, date_indices, weights):
    S = len(panel.symbols)
    ranks = build_rank_panel(panel)
    ics = []
    min_cov = max(1, len(weights) // 2)
    for di in date_indices:
        off = di * S
        scores, fwd = [], []
        for si in range(S):
            y = panel.forward[off + si]
            if not math.isfinite(y):
                continue
            comp, _cov = _composite(ranks, weights, off, si, min_cov=min_cov)
            if comp is None:
                continue
            scores.append(comp)
            fwd.append(y)
        if len(scores) >= 20:
            ic = _spearman(scores, fwd)
            if ic is not None:
                ics.append(ic)
    result = _summarize_ic_values(ics, len(date_indices))
    result["ics"] = ics
    return result


def _simulate_topk(panel, weights, date_indices, top_k=20, horizon=1,
                   cost=0.0015, exclude_limit=True):
    """横截面 Top-K 等权组合的样本外模拟(次日开盘成交, 计往返成本)。"""
    if not weights or not date_indices:
        return {"n_dates": 0, "top_k": top_k, "cum": None, "ann": None,
                "sharpe": None, "mdd": None, "hit": None,
                "bench_cum": None, "excess": None, "cost": cost}
    ranks = build_rank_panel(panel)
    S = len(panel.symbols)
    dates = list(date_indices)
    min_cov = max(1, len(weights) // 2)
    ret1 = panel.values.get("ret_1")
    rets, bench = [], []
    for di in dates:
        off = di * S
        scored = []
        for si in range(S):
            sym = panel.symbols[si]
            y = panel.forward[off + si]
            if not math.isfinite(y):
                continue
            if exclude_limit and ret1 is not None:
                r1 = ret1[off + si]
                if math.isfinite(r1) and r1 >= _price_limit(sym) / 100.0 - 0.0005:
                    continue
            comp, cov = _composite(ranks, weights, off, si, min_cov=min_cov)
            if comp is None:
                continue
            scored.append((comp, y))
        if len(scored) < top_k:
            continue
        scored.sort(key=lambda x: x[0], reverse=True)
        rets.append(_mean([y for _s, y in scored[:top_k]]) - cost)
        bench.append(_mean([y for _s, y in scored]) - cost)
    if not rets:
        return {"n_dates": 0, "top_k": top_k, "cum": None, "ann": None,
                "sharpe": None, "mdd": None, "hit": None,
                "bench_cum": None, "excess": None, "cost": cost}
    eq = 1.0
    peak = 1.0
    mdd = 0.0
    for r in rets:
        eq *= 1.0 + r
        peak = max(peak, eq)
        mdd = min(mdd, eq / peak - 1.0)
    beq = 1.0
    for r in bench:
        beq *= 1.0 + r
    n = len(rets)
    mean = _mean(rets)
    sd = _std(rets)
    periods = TRADING_DAYS / float(horizon)
    ann = eq ** (periods / n) - 1.0 if eq > 0 and n else None
    sharpe = (mean / sd * math.sqrt(periods)) if (mean is not None and sd and sd > 0) else None
    return {
        "n_dates": n, "top_k": top_k,
        "cum": eq - 1.0, "ann": ann, "sharpe": sharpe, "mdd": mdd,
        "hit": sum(1 for r in rets if r > 0) / float(n),
        "bench_cum": beq - 1.0, "excess": eq - beq,
        "cost": cost,
    }


def walk_forward(panel, stats, ic_dates, split=0.7, top_k=20, horizon=1,
                 exclude_limit=True, embargo=None, **weight_kwargs):
    n = len(ic_dates)
    if n < 20:
        return {"weights": {}, "selected": {}, "sign_map": {},
                "oos": _summarize_ic_values([], 0),
                "equal_oos": _summarize_ic_values([], 0),
                "portfolio": _simulate_topk(panel, {}, [], top_k=top_k, horizon=horizon),
                "train_dates": 0, "test_dates": 0, "test_ic_dates": [],
                "folds": [], "oos_folds": _summarize_ic_values([], 0),
                "note": "有效IC日期不足，无法做样本外检验"}
    # 前向收益跨 h 日, 训练/测试之间留出重叠窗口, 避免信息泄漏
    emb = max(0, int(horizon if embargo is None else embargo))
    cut = max(10 + emb, int(n * split))
    train_dates = ic_dates[:max(10, cut - emb)]
    test_dates = ic_dates[cut:]
    train_stats = summarize_ic(_subset_ic_stats(stats, set(train_dates)),
                               len(train_dates), len(panel.symbols))
    test_subset = _subset_ic_stats(stats, set(test_dates))
    test_stats = summarize_ic(test_subset, len(test_dates), len(panel.symbols))
    sign_map = {}
    for key in stats:
        tr = train_stats.get(key) or {}
        te = test_stats.get(key) or {}
        if (tr.get("n_dates", 0) >= 8 and te.get("n_dates", 0) >= 8
                and tr.get("mean_ic") is not None and te.get("mean_ic") is not None):
            sign_map[key] = (tr["mean_ic"] > 0) == (te["mean_ic"] > 0)
    weights, meta = select_weights(panel, train_stats, train_dates, **weight_kwargs)
    fallback = False
    if not weights and test_dates:
        # 训练段无因子通过时, 用全样本权重做样本外诊断(仅参考, 不算证据)
        all_stats_full = summarize_ic(stats, len(ic_dates), len(panel.symbols))
        weights, meta = select_weights(panel, all_stats_full, ic_dates,
                                       **weight_kwargs)
        fallback = bool(weights)
    if not weights or not test_dates:
        return {"weights": weights, "selected": meta, "sign_map": sign_map,
                "oos": _summarize_ic_values([], 0),
                "equal_oos": _summarize_ic_values([], 0),
                "portfolio": _simulate_topk(panel, {}, [], top_k=top_k, horizon=horizon),
                "train_dates": len(train_dates), "test_dates": len(test_dates),
                "test_ic_dates": test_dates,
                "folds": [], "oos_folds": _summarize_ic_values([], 0),
                "embargo": emb,
                "note": "训练集没有因子通过筛选，样本外无法评价"}
    oos = _eval_weights(panel, test_dates, weights)
    eq = {k: (1.0 if w > 0 else -1.0) / len(weights) for k, w in weights.items()}
    equal_oos = _eval_weights(panel, test_dates, eq)
    portfolio = _simulate_topk(panel, weights, test_dates,
                               top_k=top_k, horizon=horizon,
                               exclude_limit=exclude_limit)
    # 多折滚动样本外: 3 段测试窗口均落在后 50%, 训练集逐折扩张,
    # 用于判断因子组合的样本外表现是否只在某一段行情里偶然有效
    folds = []
    fold_ics = []
    fold_stats_list = []
    if n >= 30:
        for f in range(3):
            lo = int(n * (0.5 + f / 6.0))
            hi = int(n * (0.5 + (f + 1) / 6.0)) if f < 2 else n
            tr, te = ic_dates[:max(0, lo - emb)], ic_dates[lo:hi]
            if len(tr) < 10 or len(te) < 5:
                continue
            tr_stats = summarize_ic(_subset_ic_stats(stats, set(tr)),
                                    len(tr), len(panel.symbols))
            fold_stats_list.append(
                summarize_ic(_subset_ic_stats(stats, set(te)),
                             len(te), len(panel.symbols)))
            fw, _fm = select_weights(panel, tr_stats, tr, **weight_kwargs)
            if not fw:
                folds.append({"train": len(tr), "test": len(te), "ic": None})
                continue
            ev = _eval_weights(panel, te, fw)
            folds.append({"train": len(tr), "test": len(te),
                          "ic": ev.get("mean_ic"), "t": ev.get("t")})
            fold_ics.extend(ev.get("ics") or [])
    # 每个因子在 3 个滚动测试窗中的方向一致率(供最终实盘权重降权)
    factor_folds = {}
    for key in stats:
        base = (train_stats.get(key) or {}).get("mean_ic")
        if base is None:
            continue
        signs = []
        for fs in fold_stats_list:
            m = (fs.get(key) or {}).get("mean_ic")
            if m is not None:
                signs.append((m > 0) == (base > 0))
        if signs:
            factor_folds[key] = sum(signs) / float(len(signs))
    oos_folds = _summarize_ic_values(fold_ics, n) if fold_ics else _summarize_ic_values([], 0)
    return {"weights": weights, "selected": meta, "sign_map": sign_map,
            "factor_folds": factor_folds,
            "oos": oos, "equal_oos": equal_oos, "portfolio": portfolio,
            "train_dates": len(train_dates), "test_dates": len(test_dates),
            "test_ic_dates": test_dates,
            "folds": folds, "oos_folds": oos_folds, "fallback": fallback,
            "embargo": emb,
            "note": "训练段无因子, 用全样本权重做样本外诊断(偏乐观)" if fallback else ""}


# ---------------------------------------------------------------------------
# 最新截面打分与主流程
# ---------------------------------------------------------------------------

def _latest_di(panel, weights, min_names=20):
    S = len(panel.symbols)
    for di in range(len(panel.dates) - 1, -1, -1):
        off = di * S
        cov = 0
        for si in range(S):
            if any(math.isfinite(panel.values[k][off + si]) for k in weights):
                cov += 1
                if cov >= min_names:
                    return di
    return None


def _price_limit(symbol):
    if symbol.startswith("bj"):
        return 30.0
    if symbol[2:].startswith(("300", "301", "688", "689")):
        return 20.0
    return 10.0


def score_latest(panel, weights, universe_rows, threshold=None,
                 exclude_limit_up=True, smooth=3):
    if not weights or not panel.symbols:
        return []
    di = _latest_di(panel, weights)
    if di is None:
        return []
    S = len(panel.symbols)
    off = di * S
    rank_panel = build_rank_panel(panel)
    by_symbol = {r["symbol"]: r for r in universe_rows}
    total_abs_w = sum(abs(w) for w in weights.values()) or 1.0
    rows = []
    for si, sym in enumerate(panel.symbols):
        total = 0.0
        abs_total = 0.0
        cov = 0
        cat_sum = {k: 0.0 for k, _ in CATEGORIES}
        cat_abs = {k: 0.0 for k, _ in CATEGORIES}
        contribs = []
        for key, w in weights.items():
            rk = rank_panel[key][off + si]
            if not math.isfinite(rk):
                continue
            cov += 1
            c = w * (rk - 0.5)
            total += c
            abs_total += abs(w)
            cat = FACTOR_DEFS[key][1]
            cat_sum[cat] += c
            cat_abs[cat] += abs(w)
            contribs.append((c, key))
        if cov == 0 or abs_total <= 0:
            continue
        # 原始加权分位(缺失因子已按可用权重归一化); 最终得分再做横截面分位映射
        comp = total / abs_total
        # 近 N 日合成值平均, 降低单日噪声与换手
        if smooth and smooth > 1 and di > 0:
            vals = [comp]
            for dj in range(max(0, di - smooth + 1), di):
                cj, _c = _composite(rank_panel, weights, dj * S, si)
                if cj is not None:
                    vals.append(cj)
            comp = sum(vals) / len(vals)
        # 缺失因子越多越向中性收缩, 避免只有 1-2 个因子数据时被推到极端分位
        cov_ratio = min(1.0, abs_total / total_abs_w)
        comp *= 0.5 + 0.5 * cov_ratio
        cat_comp = {cat: (cat_sum[cat] / cat_abs[cat] if cat_abs[cat] > 0 else None)
                    for cat, _label in CATEGORIES}
        contribs.sort(key=lambda x: abs(x[0]), reverse=True)
        top = []
        for c, key in contribs[:3]:
            top.append(f"{FACTOR_DEFS[key][0]}{'+' if c >= 0 else '-'}")
        ma_dev = {}
        for k in (5, 10, 20, 60):
            v = panel.values.get(f"ma_dev_{k}")
            if v is not None:
                x = v[off + si]
                if math.isfinite(x):
                    ma_dev[k] = x
        up = [str(k) for k in (5, 10, 20, 60)
              if ma_dev.get(k) is not None and ma_dev[k] >= 0]
        down = [str(k) for k in (5, 10, 20, 60)
                if ma_dev.get(k) is not None and ma_dev[k] < 0]
        parts = []
        if up:
            parts.append("上" + ",".join(up))
        if down:
            parts.append("下" + ",".join(down))
        ma_status = " ".join(parts) if parts else "—"
        ma_above = [k for k in (5, 10, 20, 60)
                    if ma_dev.get(k) is not None and ma_dev[k] >= 0]
        vol_prev2 = None
        if di >= 2:
            v0 = panel.volumes[off + si]
            v2 = panel.volumes[(di - 2) * S + si]
            if math.isfinite(v0) and math.isfinite(v2) and v2 > 0:
                vol_prev2 = v0 / v2
        u = by_symbol.get(sym, {})
        pct = u.get("pct")
        if exclude_limit_up and pct is not None and pct >= _price_limit(sym) - 0.05:
            continue
        vol20 = panel.values["realvol_20"][off + si]
        flow_latest = {}
        for key in ("flow_main_1", "flow_main_5", "flow_main_20",
                    "flow_super_5", "flow_persist_10", "flow_accel",
                    "lhb_net_20", "lhb_days_20",
                    "ep_ttm", "bp_mrq", "sp_ttm", "ep_chg_20", "pb_pct_120"):
            arr = panel.values.get(key)
            if arr is not None:
                x = arr[off + si]
                if math.isfinite(x):
                    flow_latest[key] = x
        rows.append({
            "code": u.get("code") or sym[2:],
            "name": u.get("name") or "",
            "symbol": sym,
            "price": u.get("price"),
            "pct": pct,
            "amount": u.get("amount"),
            "turnover": u.get("turnover"),
            "score": None,
            "rank": 0,
            "cat_scores": {},
            "_comp": comp,
            "_cat_comp": cat_comp,
            "top": " ".join(top) if top else "—",
            "coverage": cov / float(len(weights)),
            "ma_dev": ma_dev, "ma_status": ma_status, "ma_above": ma_above,
            "vol_prev2": vol_prev2,
            "vol20": vol20 if math.isfinite(vol20) else None,
            "asof": panel.dates[di],
            "industry": u.get("industry") or u.get("sector") or "…",
            "flow_main_1": flow_latest.get("flow_main_1"),
            "flow_main_5": flow_latest.get("flow_main_5"),
            "flow_main_20": flow_latest.get("flow_main_20"),
            "flow_super_5": flow_latest.get("flow_super_5"),
            "flow_persist_10": flow_latest.get("flow_persist_10"),
            "flow_accel": flow_latest.get("flow_accel"),
            "lhb_net_20": flow_latest.get("lhb_net_20"),
            "lhb_days_20": flow_latest.get("lhb_days_20"),
            "ep_ttm": flow_latest.get("ep_ttm"),
            "bp_mrq": flow_latest.get("bp_mrq"),
            "sp_ttm": flow_latest.get("sp_ttm"),
            "ep_chg_20": flow_latest.get("ep_chg_20"),
            "pb_pct_120": flow_latest.get("pb_pct_120"),
            "pe_ttm": ((1.0 / flow_latest["ep_ttm"])
                       if flow_latest.get("ep_ttm") else u.get("pe")),
            "pb_mrq": ((1.0 / flow_latest["bp_mrq"])
                       if flow_latest.get("bp_mrq") else u.get("pb")),
        })
    rows.sort(key=lambda r: r.get("_comp") or -1e18, reverse=True)
    # 行业集中度: 同一行业进入前列超过3只后逐只小幅降权, 避免候选被单一板块占满
    if len(rows) >= 10:
        counts = {}
        for r in rows:
            ind = r.get("industry")
            if not ind or ind in ("…", "—", ""):
                continue
            c = counts.get(ind, 0)
            if c >= 3:
                r["_comp"] = (r.get("_comp") or 0.0) - min(0.012, 0.003 * (c - 2))
                r["industry_crowded"] = True
            counts[ind] = c + 1
        rows.sort(key=lambda r: r.get("_comp") or -1e18, reverse=True)
    # 合成值映射为横截面分位得分(0~100): 阈值 85/95 才有明确统计含义
    if rows:
        pr = _percentile_rank([r.get("_comp") for r in rows])
        for r, p in zip(rows, pr):
            r["score"] = 50.0 if p is None else 100.0 * p
        for cat, _label in CATEGORIES:
            pr = _percentile_rank([(r.get("_cat_comp") or {}).get(cat) for r in rows])
            for r, p in zip(rows, pr):
                r["cat_scores"][cat] = None if p is None else 100.0 * p
        for r in rows:
            r.pop("_comp", None)
            r.pop("_cat_comp", None)
        rows.sort(key=lambda r: r["score"], reverse=True)
    for i, r in enumerate(rows):
        r["rank"] = i + 1
    if threshold is not None:
        rows = [r for r in rows if r["score"] >= threshold]
    return rows


def _evidence_ok(wf):
    oos = wf.get("oos") or {}
    pf = wf.get("portfolio") or {}
    folds = [f for f in (wf.get("folds") or []) if f.get("ic") is not None]
    fold_stable = (not folds) or (sum(1 for f in folds if f["ic"] > 0) * 2 >= len(folds))
    return bool(not wf.get("fallback")
                and oos.get("mean_ic") is not None and oos["mean_ic"] > 0
                and (pf.get("excess") is None or pf["excess"] > 0)
                and fold_stable)


def annotate_advice(rows, wf, vol_cap=0.8, market_ok=True):
    """基于因子得分、横截面排名和样本外证据, 标注次日研究候选。
    样本外 IC/组合超额不同时为正时, 不输出"强候选/候选", 最多"谨慎候选";
    指数跌破 MA20 时整体降一级。"""
    oos = wf.get("oos") or {}
    pf = wf.get("portfolio") or {}
    oos_ic = oos.get("mean_ic")
    excess = pf.get("excess")
    folds = [f for f in (wf.get("folds") or []) if f.get("ic") is not None]
    fold_stable = (not folds) or (sum(1 for f in folds if f["ic"] > 0) * 2 >= len(folds))
    evidence = (not wf.get("fallback")
                and oos_ic is not None and oos_ic > 0
                and (excess is None or excess > 0) and fold_stable)
    n = len(rows)
    for r in rows:
        score = r.get("score")
        rank = r.get("rank") or 1
        cov = r.get("coverage") or 0.0
        pct_rank = 1.0 - (rank - 1) / float(max(1, n - 1))
        label, reason = "观察", "得分中性"
        if score is None or cov < 0.5:
            label, reason = "数据不足", "因子覆盖不足"
        elif evidence and score >= 95 and pct_rank >= 0.95:
            label, reason = "强候选", "得分前5% + 样本外正向"
        elif evidence and score >= 85 and pct_rank >= 0.85:
            label, reason = "候选", "得分前15% + 样本外正向"
        elif (not evidence) and score >= 90 and pct_rank >= 0.90:
            label, reason = "谨慎候选", "得分靠前，但样本外证据不足"
        elif score >= 60:
            label, reason = "观察", "得分中性偏强"
        else:
            label, reason = "回避", "得分偏低"
        vol = r.get("vol20")
        if vol is not None and vol > vol_cap:
            if label == "强候选":
                label = "候选"
                reason += "；20日波动偏高"
            elif label == "候选":
                label = "观察"
                reason += "；20日波动偏高"
            elif label == "谨慎候选":
                reason += "；20日波动偏高"
        if not market_ok:
            if label == "强候选":
                label = "候选"
                reason += "；指数跌破MA20"
            elif label == "候选":
                label = "观察"
                reason += "；指数跌破MA20"
            elif label == "谨慎候选":
                reason += "；指数跌破MA20"
        pct = r.get("pct")
        if pct is not None and pct >= 7:
            reason += "；当日涨幅偏高"
        if r.get("industry_crowded"):
            reason += "；行业集中度降权"
        r["advice"] = label
        r["advice_reason"] = reason
        r["evidence"] = "正向" if evidence else "不足"
    return rows


def _empty_factor_row(key):
    return {
        "key": key, "label": FACTOR_DEFS[key][0],
        "category": FACTOR_DEFS[key][1],
        "category_label": CATEGORY_LABEL[FACTOR_DEFS[key][1]],
        "mean_ic": None, "icir": None, "t": None, "t_ols": None, "coverage": 0.0,
        "recent_ic": None, "win_rate": None, "ew_icir": None,
        "sign": 0, "weight": 0.0, "status": "无数据", "n_dates": 0,
        "logic": "无先验", "thesis": FACTOR_PRIOR.get(key, (0, ""))[1],
        "turnover": None, "fdr": None,
    }


def score_calibration(panel, weights, date_indices, buckets=5):
    """历史综合分位桶 -> 前瞻收益均值/胜率, 用于解释分数含义。"""
    if not weights or not date_indices:
        return []
    S = len(panel.symbols)
    ranks = build_rank_panel(panel)
    min_cov = max(1, len(weights) // 2)
    samples = []
    for di in date_indices:
        off = di * S
        comps, fwds = [], []
        for si in range(S):
            y = panel.forward[off + si]
            if not math.isfinite(y):
                continue
            c, _cov = _composite(ranks, weights, off, si, min_cov=min_cov)
            if c is None:
                continue
            comps.append(c)
            fwds.append(y)
        if len(comps) < 20:
            continue
        pr = _percentile_rank(comps)
        for p, f in zip(pr, fwds):
            if p is not None:
                samples.append((p, f))
    out = []
    for b in range(buckets):
        lo, hi = b / float(buckets), (b + 1) / float(buckets)
        vals = [f for p, f in samples
                if p >= lo and (p < hi or b == buckets - 1)]
        if vals:
            out.append({"bucket": f"{int(lo * 100)}-{int(hi * 100)}%",
                        "n": len(vals), "mean_ret": _mean(vals),
                        "hit": sum(1 for x in vals if x > 0) / float(len(vals))})
    return out


def run_factor_screen(limit=300, lookback=250, horizon=1, bars_n=320,
                      exclude_st=True, exclude_limit_up=True, threshold=None,
                      entry_lag=1, return_mode="open_to_close", workers=4,
                      use_cache=True, market="a", progress_cb=None,
                      cancel_event=None, neutralize=False,
                      industry_neutral=False):
    t0 = time.time()
    if market == "crypto":
        _emit(progress_cb, "universe", 0, 1, "抓取加密成交额池...")
        universe = fetch_crypto_universe(limit)
        exclude_limit_up = False
    elif market == "etf":
        _emit(progress_cb, "universe", 0, 1, "抓取 ETF 成交额池...")
        universe = fetch_sina_universe(limit, exclude_st=False,
                                       node="etf_hq_fund", market="etf")
    elif market == "us":
        _emit(progress_cb, "universe", 0, 1, "抓取美股列表...")
        try:
            universe = fetch_us_universe(limit)
        except Exception:
            universe = []
        if not universe:
            universe = [{"symbol": "us" + x, "code": x, "name": x,
                         "price": None, "pct": None, "amount": 0,
                         "turnover": None, "market": "us"}
                        for x in US_FALLBACK[:limit]]
        exclude_limit_up = False
    elif market == "all":
        _emit(progress_cb, "universe", 0, 1, "抓取个股+ETF成交额池...")
        a_rows = fetch_sina_universe(limit, exclude_st, market="a")
        e_rows = fetch_sina_universe(limit, exclude_st=False,
                                     node="etf_hq_fund", market="etf")
        universe = sorted(a_rows + e_rows,
                          key=lambda r: r.get("amount") or 0, reverse=True)[:limit]
    else:
        _emit(progress_cb, "universe", 0, 1, "抓取成交额股票池...")
        universe = fetch_sina_universe(limit, exclude_st, market="a")
    if not universe:
        raise RuntimeError("池为空: 数据接口失败或被限流")
    symbols = [u["symbol"] for u in universe]
    # 行业/规模中性化: 东财 A股列表一次给出行业与流通市值; 覆盖不足时自动降级
    style = {}
    if market in ("a", "all", "etf"):
        try:
            style = fetch_a_style_map(max(limit, len(symbols)))
        except Exception:
            style = {}
    size_map = {}
    industry_map = {}
    for u in universe:
        sym = u["symbol"]
        st = style.get(sym) or {}
        if st.get("cap"):
            size_map[sym] = st["cap"]
        else:
            cap = u.get("float_cap") or u.get("mktcap")
            if cap:
                size_map[sym] = cap * 1e4        # 新浪为万元 -> 元
            elif u.get("market_cap"):
                size_map[sym] = u["market_cap"]  # 美股为美元市值
        ind = st.get("industry") or u.get("industry")
        if ind:
            industry_map[sym] = ind
    # 东财列表不可用时, 用已缓存的行业(选股器/评估产生)补齐
    if len(industry_map) < max(20, int(len(symbols) * 0.6)):
        try:
            with open(INDUSTRY_CACHE_FILE, "r", encoding="utf-8") as f:
                icache = json.load(f)
        except Exception:
            icache = {}
        for u in universe:
            sym = u["symbol"]
            if not industry_map.get(sym):
                ind = icache.get(sym)
                if ind and ind != "—":
                    industry_map[sym] = ind
    if len(size_map) < max(20, len(symbols) // 2):
        size_map = {}
    stock_syms = [s for s in symbols if not _is_etf_symbol(s)]
    ind_cov = sum(1 for s in stock_syms if industry_map.get(s))
    use_industry = bool(industry_neutral and stock_syms
                        and ind_cov >= max(20, int(len(stock_syms) * 0.3)))
    if not use_industry:
        industry_map = {}
    _check(cancel_event)

    cache = _load_cache() if use_cache else {"bars": {}, "miss": {}}
    _emit(progress_cb, "bars", 0, len(symbols), "抓取日K...")
    bars_by_symbol, cache_hits, sources = fetch_universe_bars(
        symbols, n=bars_n, cache=cache, workers=workers,
        progress_cb=progress_cb, cancel_event=cancel_event, market=market)
    if use_cache:
        _save_cache(cache)
    if len(bars_by_symbol) < 20:
        raise RuntimeError(f"可用日K不足({len(bars_by_symbol)}只), 请稍后重试")
    _check(cancel_event)

    _emit(progress_cb, "panel", 0, 1, "抓取指数并构建因子面板...")
    if market == "crypto":
        index_bars = fetch_crypto_bars("BTCUSDT", bars_n)
    elif market == "us":
        index_bars = fetch_us_index_bars(bars_n)
    else:
        index_bars = fetch_index_bars(bars_n)
    flow_map = {}
    if market in ("a", "all", "us"):
        _emit(progress_cb, "flow", 0, len(bars_by_symbol), "抓取主力资金流...")
        flow_map = fetch_flow_histories(
            list(bars_by_symbol), n=max(80, int(lookback) + 30),
            workers=max(6, int(workers)), use_cache=use_cache,
            progress_cb=progress_cb, cancel_event=cancel_event)
    elif market == "crypto":
        # 加密没有"主力单", 用 Binance 主动买入占比作为资金流代理(已在抓K时生成)
        fc = _load_flow_cache()
        for sym in bars_by_symbol:
            ent = fc.get(sym)
            if ent and ent.get("rows"):
                flow_map[sym] = ent["rows"]
    # 龙虎榜机构席位(仅 A股/ETF 池)
    lhb_map, lhb_start = {}, None
    if market in ("a", "all"):
        _emit(progress_cb, "flow", 0, 1, "抓取龙虎榜机构席位...")
        try:
            lhb_map, lhb_start = fetch_lhb_history(
                days=max(90, int(lookback) + 40), use_cache=use_cache)
        except Exception:
            lhb_map, lhb_start = {}, None
    # 估值历史(仅 A股; ETF/美股/加密无 PE/PB 日频序列)
    val_map = {}
    if market in ("a", "all"):
        stocks_only = [s for s in bars_by_symbol if not _is_etf_symbol(s)]
        _emit(progress_cb, "value", 0, len(stocks_only), "抓取估值历史...")
        val_map = fetch_valuations(
            stocks_only, workers=max(6, int(workers)), use_cache=use_cache,
            progress_cb=progress_cb, cancel_event=cancel_event)
    panel = build_panel(bars_by_symbol, index_bars, lookback=lookback,
                        horizon=horizon, entry_lag=entry_lag,
                        return_mode=return_mode, progress_cb=progress_cb,
                        cancel_event=cancel_event,
                        size_map=size_map if neutralize else None,
                        industry_map=industry_map if use_industry else None,
                        flow_map=flow_map, lhb_map=lhb_map,
                        lhb_start=lhb_start, val_map=val_map)
    panel.neutralize = bool(neutralize and panel.sizes is not None)
    panel.use_industry = use_industry
    _check(cancel_event)

    _emit(progress_cb, "ic", 0, 1, "构建横截面排名...")
    build_rank_panel(panel, progress_cb=progress_cb, cancel_event=cancel_event)
    _emit(progress_cb, "ic", 0, 1, "计算 RankIC...")
    stats, ic_dates = compute_ic(panel, date_indices=list(range(len(panel.dates))),
                                 min_names=20, horizon=horizon)
    if not ic_dates:
        raise RuntimeError("没有足够的有效前瞻收益, 无法计算 IC")
    all_stats = summarize_ic(stats, len(ic_dates), len(panel.symbols))
    vol_analysis = analyze_volume(panel, horizon=horizon)

    wf = walk_forward(panel, stats, ic_dates, top_k=20, horizon=horizon,
                      exclude_limit=exclude_limit_up)
    live_weights, live_meta = ensemble_weights(
        panel, stats, ic_dates, sign_map=wf.get("sign_map"),
        fold_map=wf.get("factor_folds"))
    if not live_weights and wf.get("weights"):
        # 全样本贪心在采样日期上可能没有正增量; 退回训练段权重, 避免整轮无候选
        live_weights = dict(wf["weights"])
        live_meta = dict(wf.get("selected") or {})
    regime = _index_regime(index_bars)
    regime_blend = False
    # 行情分状态权重: 用当前状态(指数在/不在MA20)的历史交易日单独选一套因子,
    # 与全样本权重 50/50 混合, 让弱市/强市用不同的因子组合。
    if live_weights and regime is not None:
        try:
            regime_map = _index_regime_series(index_bars)
            reg_dates = [di for di in ic_dates
                         if regime_map.get(panel.dates[di]) == regime]
            if len(reg_dates) >= max(50, int(len(ic_dates) * 0.30)):
                rw, _rm = ensemble_weights(
                    panel, stats, reg_dates, sign_map=wf.get("sign_map"),
                    fold_map=wf.get("factor_folds"))
                if rw:
                    keys = set(live_weights) | set(rw)
                    blend = {k: 0.5 * live_weights.get(k, 0.0)
                             + 0.5 * rw.get(k, 0.0) for k in keys}
                    blend = {k: v for k, v in blend.items() if abs(v) > 0.005}
                    if blend:
                        live_weights = _cap_weights(blend, cap=0.35)
                        for k, v in live_weights.items():
                            lm = live_meta.get(k)
                            if isinstance(lm, dict):
                                lm["weight"] = v
                            else:
                                live_meta[k] = {"sign": 1.0 if v > 0 else -1.0,
                                                "strength": abs(v),
                                                "weight": v, "reason": "行情加权"}
                        for k, lm in live_meta.items():
                            if (not k.startswith("__") and isinstance(lm, dict)
                                    and k not in live_weights):
                                lm["weight"] = 0.0
                                if lm.get("reason") == "入选":
                                    lm["reason"] = "行情加权后剔除"
                        regime_blend = True
        except Exception:
            regime_blend = False
    # 弱市静态倾斜: 行情分状态权重不可用时作为兜底
    if live_weights and regime is False and not regime_blend:
        tilted = {}
        for key, w in live_weights.items():
            cat = FACTOR_DEFS[key][1]
            mult = (0.7 if cat in ("momentum", "trend")
                    else 1.15 if cat in ("volatility", "value") else 1.0)
            tilted[key] = w * mult
        total_w = sum(abs(v) for v in tilted.values())
        if total_w > 0:
            live_weights = {k: v / total_w for k, v in tilted.items()}
            for k, v in live_weights.items():
                lm = live_meta.get(k)
                if isinstance(lm, dict):
                    lm["weight"] = v
    stocks = score_latest(panel, live_weights, universe, threshold=threshold,
                          exclude_limit_up=exclude_limit_up)
    calib_dates = wf.get("test_ic_dates") or []
    if len(calib_dates) >= 20:
        calibration = score_calibration(panel, live_weights, calib_dates)
        calib_scope = "样本外"
    else:
        calibration = score_calibration(panel, live_weights, ic_dates)
        calib_scope = "全样本"
    stocks = annotate_advice(stocks, wf,
                             vol_cap=1.5 if market == "crypto" else 0.8,
                             market_ok=True if regime is None else regime)
    market_by_symbol = {u.get("symbol"): u.get("market", market) for u in universe}
    for r in stocks:
        r["market"] = market_by_symbol.get(r.get("symbol"), market)
    n_strong = sum(1 for r in stocks if r.get("advice") == "强候选")
    n_buy = sum(1 for r in stocks if r.get("advice") in ("强候选", "候选"))
    n_caution = sum(1 for r in stocks if r.get("advice") == "谨慎候选")

    factor_rows = []
    for key in FACTOR_KEYS:
        st = all_stats.get(key)
        if st is None or st["mean_ic"] is None:
            factor_rows.append(_empty_factor_row(key))
            continue
        lm = live_meta.get(key, {})
        w = lm.get("weight", 0.0)
        status = "入选" if w else lm.get("reason", "未入选")
        turnover = lm.get("turnover")
        if turnover is None and w:
            turnover = _rank_turnover(panel, key, ic_dates, len(panel.symbols))
        factor_rows.append({
            "key": key, "label": FACTOR_DEFS[key][0],
            "category": FACTOR_DEFS[key][1],
            "category_label": CATEGORY_LABEL[FACTOR_DEFS[key][1]],
            "mean_ic": st["mean_ic"], "icir": st["icir"], "t": st["t"],
            "t_ols": st.get("t_ols"),
            "coverage": st["coverage"],
            "recent_ic": st.get("recent_mean_ic"),
            "win_rate": st.get("win_rate"),
            "ew_icir": st.get("ew_icir"),
            "sign": 1 if ((st.get("ew_mean_ic") if st.get("ew_mean_ic") is not None
                           else st["mean_ic"]) > 0) else -1,
            "weight": w, "status": status, "n_dates": st["n_dates"],
            "logic": _logic_status(key, st),
            "thesis": FACTOR_PRIOR.get(key, (0, ""))[1],
            "turnover": turnover,
            "fdr": lm.get("fdr"),
        })
    factor_rows.sort(key=lambda r: (abs(r["weight"]), abs(r["mean_ic"] or 0)),
                     reverse=True)

    warnings = []
    if wf.get("oos", {}).get("mean_ic") is None:
        warnings.append("样本外检验不可用")
    elif wf["oos"]["mean_ic"] is not None and wf["oos"]["mean_ic"] <= 0:
        warnings.append("样本外RankIC不为正, 因子组合缺乏稳定证据")
    if len(panel.symbols) < 50:
        warnings.append("有效标的数较少, 横截面统计不稳定")
    if len(ic_dates) < 40:
        warnings.append(f"有效IC日期仅{len(ic_dates)}天, 因子选择易过拟合")
    if market != "crypto" and sources.get("sina"):
        warnings.append(f"{sources['sina']}只日K使用新浪不复权回退, 除权日附近因子可能失真")
    if sources.get("okx"):
        warnings.append(f"{sources['okx']}只加密日K使用OKX回退")
    if sources.get("coinbase"):
        warnings.append(f"{sources['coinbase']}只加密日K使用Coinbase回退(资金流为日内位置近似)")
    if sources.get("nasdaq"):
        warnings.append(f"{sources['nasdaq']}只美股日K使用Nasdaq回退")
    pf = wf.get("portfolio") or {}
    if pf.get("excess") is not None and pf["excess"] <= 0:
        warnings.append("样本外Top20未跑赢等权基准, 买入标注已降级")
    if regime is False:
        warnings.append("指数跌破MA20, 买入标注已整体降级")
    if panel.use_industry:
        warnings.append("因子已做行业+规模中性化")
    elif panel.neutralize:
        warnings.append("因子已做规模中性化(行业数据覆盖不足)")
    gate_used = live_meta.get("__gate__")
    gate_req = live_meta.get("__gate_requested__")
    if (gate_used is not None and gate_req is not None
            and gate_used < gate_req - 1e-9):
        warnings.append(f"严格t门槛下因子不足, 已放宽至{gate_used:g}")
    if wf.get("fallback"):
        warnings.append("训练段无因子通过, 样本外数值使用全样本权重, 仅作诊断")
    if market == "crypto":
        warnings.append("加密日K为UTC日线, 当日未收盘bar不参与; 7x24交易无涨跌停")
    else:
        try:
            _today, _mins = _bj_now()
            if _mins < 15 * 60 + 10:
                warnings.append("盘中运行: 因子基于最近完整交易日, 收盘后信号更完整")
        except Exception:
            pass

    meta = {
        "market": market,
        "universe_label": {"a": "个股", "etf": "ETF", "crypto": "加密货币",
                           "us": "美股", "all": "个股+ETF"}.get(market, market),
        "n_universe": len(universe),
        "n_symbols": len(panel.symbols),
        "n_dates": len(panel.dates),
        "n_ic_dates": len(ic_dates),
        "n_candidates": len(stocks),
        "n_strong": n_strong,
        "n_buy": n_buy,
        "n_caution": n_caution,
        "evidence_ok": _evidence_ok(wf),
        "neutralize": bool(panel.neutralize),
        "industry_neutral": bool(panel.use_industry),
        "t_gate": live_meta.get("__gate__"),
        "fallback": bool(wf.get("fallback")),
        "market_regime": ("up" if regime else "down") if regime is not None else "unknown",
        "asof": stocks[0]["asof"] if stocks else (panel.dates[-1] if panel.dates else ""),
        "horizon": horizon,
        "entry_lag": entry_lag,
        "return_mode": return_mode,
        "selected": len([r for r in factor_rows if r["weight"]]),
        "ensemble": live_meta.get("__ensemble__"),
        "regime_blend": bool(regime_blend),
        "calibration_scope": calib_scope,
        "cache_hits": cache_hits,
        "sources": sources,
        "elapsed": time.time() - t0,
        "warnings": warnings,
        "status": "OK" if live_weights else "无因子通过统计筛选",
        "volume_best": (vol_analysis.get("best") or {}).get("threshold"),
    }
    _emit(progress_cb, "done", 1, 1,
          f"完成: {len(stocks)} 只候选 · 入选因子 {meta['selected']} 个")
    return {
        "stocks": stocks,
        "factor_stats": factor_rows,
        "walk_forward": wf,
        "weights": live_weights,
        "volume_analysis": vol_analysis,
        "meta": meta,
        "gate": live_meta.get("__gate__"),
        "fdr": live_meta.get("__fdr__"),
        "fdr_q": live_meta.get("__fdr_q__"),
        "embargo": wf.get("embargo"),
        "ensemble": live_meta.get("__ensemble__"),
        "calibration": calibration,
        "calibration_scope": calib_scope,
        "regime_blend": bool(regime_blend),
    }


# ---------------------------------------------------------------------------
# 自检 / 命令行
# ---------------------------------------------------------------------------

def _synth_bars(n_symbols=80, n_days=320, seed=42):
    rnd = random.Random(seed)
    start = datetime.date(2025, 1, 2)
    dates = []
    d = start
    while len(dates) < n_days:
        if d.weekday() < 5:
            dates.append(d.isoformat())
        d += datetime.timedelta(days=1)

    market = []
    idx_bars = []
    idx_close = 3000.0
    for i, date in enumerate(dates):
        mret = 0.0002 + rnd.gauss(0, 0.008)
        market.append(mret)
        prev = idx_close
        idx_close = prev * (1 + mret)
        idx_bars.append((date, prev, idx_close, max(prev, idx_close) * 1.002,
                         min(prev, idx_close) * 0.998, 1e8))

    bars_by_symbol = {}
    for s in range(n_symbols):
        closes = [10.0 + rnd.random() * 30.0]
        rows = []
        for i in range(1, n_days):
            prev = closes[-1]
            past5 = (closes[-1] / closes[-6] - 1.0) if len(closes) >= 6 else 0.0
            intraday = 0.001 + 0.20 * past5 + market[i] + rnd.gauss(0, 0.018)
            intraday = max(-0.09, min(0.09, intraday))
            gap = max(-0.05, min(0.05, rnd.gauss(0, 0.004)))
            o = prev * (1 + gap)
            c = o * (1 + intraday)
            h = max(o, c) * (1 + abs(rnd.gauss(0, 0.004)))
            l = min(o, c) * (1 - abs(rnd.gauss(0, 0.004)))
            v = max(1000.0, 1e6 * (1 + abs(rnd.gauss(0, 0.35))))
            closes.append(c)
            rows.append((dates[i], o, c, h, l, v))
        sym = f"sh{600000 + s:06d}"
        bars_by_symbol[sym] = rows
    return bars_by_symbol, idx_bars


def _run_selftest():
    ok = True

    def check(name, cond):
        nonlocal ok
        print(("PASS " if cond else "FAIL ") + name)
        if not cond:
            ok = False

    check("Spearman monotonic", abs((_spearman(list(range(20)), list(range(20))) or 0) - 1) < 1e-9)
    check("percentile rank bounds", all(0 <= x <= 1 for x in _percentile_rank([1, 2, 3, 4])))

    bars_by_symbol, idx_bars = _synth_bars()
    idx_ret, idx_ret20 = _index_maps(idx_bars)
    sym = next(iter(bars_by_symbol))
    full = compute_symbol_factors(bars_by_symbol[sym], idx_ret, idx_ret20)
    cut_date = sorted(full)[150]
    cut_idx = next(i for i, b in enumerate(bars_by_symbol[sym]) if b[0] == cut_date)
    trunc = compute_symbol_factors(bars_by_symbol[sym][:cut_idx + 1], idx_ret, idx_ret20)
    check("truncation invariance", all(
        abs(full[cut_date][k] - trunc[cut_date][k]) < 1e-9
        for k in ("ret_5", "realvol_20", "rsi_14", "ma_dev_20")
        if k in full[cut_date] and k in trunc[cut_date]))
    new_keys = ("risk_adj_mom_20", "risk_adj_mom_60", "idio_vol_60",
                "vol_surge_1", "obv_slope_5", "cmf_20", "vwap_dev_20",
                "amt_up_ratio_20", "kline_body_20", "intraday_ret_5",
                "intraday_ret_20", "upper_shadow_5", "lower_shadow_5",
                "donchian_pos_20", "high_60_prox", "breakout_20", "vw_ret_20",
                "boll_bw_20", "boll_bw_chg_20", "aroon_osc_25",
                "rsi14_slope_5", "adx_slope_5", "ma_align", "ma20_slope_5",
                "trend_lin_20", "macd_hist_slope_5")
    check("new kline/indicator factors present",
          all(k in full[cut_date] for k in new_keys))
    check("new factors truncation invariance", all(
        abs(full[cut_date][k] - trunc[cut_date][k]) < 1e-9
        for k in new_keys
        if k in full[cut_date] and k in trunc[cut_date]))
    check("cmf/aroon/trend_lin bounds", all(
        (not ("cmf_20" in row and abs(row["cmf_20"]) > 1.0001))
        and (not ("aroon_osc_25" in row and abs(row["aroon_osc_25"]) > 1.0001))
        and (not ("trend_lin_20" in row and abs(row["trend_lin_20"]) > 1.0001))
        for row in full.values()))
    up_bars = [(f"d{i}", 10.0 + i, 10.0 + i, 10.5 + i, 9.5 + i, 1.0)
               for i in range(40)]
    aroon_up = _aroon_osc_series([b[3] for b in up_bars],
                                 [b[4] for b in up_bars], 25)
    check("aroon oscillator monotonic", abs((aroon_up[-1] or 0) - 1.0) < 1e-9)

    panel = build_panel(bars_by_symbol, idx_bars, lookback=200, horizon=1)
    check("panel dimensions", len(panel.symbols) == len(bars_by_symbol) and len(panel.dates) == 200)
    stats, used = compute_ic(panel, date_indices=list(range(len(panel.dates))), horizon=1)
    check("IC dates", len(used) > 50)
    all_stats = summarize_ic(stats, len(used), len(panel.symbols))
    check("factor stats finite", sum(1 for s in all_stats.values()
                                     if s["mean_ic"] is not None) >= 20)
    wf = walk_forward(panel, stats, used)
    weights = wf.get("weights") or {}
    check("weights normalized", not weights or abs(sum(abs(w) for w in weights.values()) - 1) < 1e-6)
    check("OOS evaluated", wf.get("oos", {}).get("mean_ic") is not None)

    universe = [{"symbol": s, "code": s[2:], "name": s, "price": 10.0,
                 "pct": 1.0, "amount": 1e8, "turnover": 2.0}
                for s in panel.symbols]
    live_w, _meta = select_weights(panel, all_stats, used)
    stocks = score_latest(panel, live_w, universe, threshold=None)
    check("latest scores", bool(stocks) and all(0 <= r["score"] <= 100 for r in stocks))

    # 前瞻收益对齐: 信号日 t, t+1 开盘买入, t+1 收盘卖出
    simple = [("d0", 10.0, 10.0, 10.0, 10.0, 1.0),
              ("d1", 11.0, 12.0, 12.0, 10.5, 1.0),
              ("d2", 12.0, 13.0, 13.0, 11.0, 1.0)]
    simple_dates = ["d0", "d1", "d2"]
    fwd = _forward_return_dates({b[0]: b for b in simple}, simple_dates,
                                0, horizon=1, entry_lag=1)
    check("forward return alignment", abs((fwd or 0) - (12.0 / 11.0 - 1.0)) < 1e-12)

    print("SELFTEST", "OK" if ok else "FAILED")
    return ok


def _fmt_num(v, spec):
    return "--" if v is None else format(v, spec)


def _pct(v):
    return "--" if v is None else f"{v:+.2%}"


def _print_live(result):
    meta = result["meta"]
    wf = result["walk_forward"]
    print(f"{meta.get('universe_label', '池')} {meta['n_universe']} · 有效 {meta['n_symbols']} · "
          f"日期 {meta['n_dates']} · asof {meta['asof']} · "
          f"入选因子 {meta['selected']} · 用时 {meta['elapsed']:.1f}s")
    for w in meta.get("warnings") or []:
        print("WARN", w)
    print("\n因子 (按|权重|排序):")
    print(f"{'因子':<20}{'类别':<8}{'IC':>8}{'ICIR':>8}{'t':>8}{'覆盖':>7}"
          f"{'近20IC':>9}{'胜率':>6}{'权重':>9}  状态")
    for r in result["factor_stats"][:25]:
        recent = r.get("recent_ic")
        win = r.get("win_rate")
        print("%-20s%-8s%8s%8s%8s%6.0f%%%9s%5s%%%+8.1f%%  %s" % (
            r["label"], r["category_label"],
            _fmt_num(r["mean_ic"], "+.4f"),
            _fmt_num(r["icir"], "+.2f"),
            _fmt_num(r["t"], "+.1f"),
            r["coverage"] * 100,
            _fmt_num(recent, "+.4f"),
            "--" if win is None else "%.0f" % (win * 100),
            r["weight"] * 100, r["status"]))
    oos = wf.get("oos") or {}
    eq = wf.get("equal_oos") or {}
    print(f"\n样本外 RankIC {_fmt_num(oos.get('mean_ic'), '+.4f')} · "
          f"等权基准 {_fmt_num(eq.get('mean_ic'), '+.4f')} "
          f"· 训练/测试日期 {wf.get('train_dates')}/{wf.get('test_dates')}")
    print(f"\n次日研究标注: 强候选 {meta.get('n_strong', 0)} · "
          f"候选 {meta.get('n_buy', 0) - meta.get('n_strong', 0)} · "
          f"谨慎候选 {meta.get('n_caution', 0)} · "
          f"样本外证据 {'正向' if meta.get('evidence_ok') else '不足'}")
    print("\n筛选结果 (前20):")
    print(f"{'排名':>4} {'代码':<8}{'名称':<12}{'涨跌幅':>8}{'得分':>7}{'建议':<9}  主要贡献")
    for r in result["stocks"][:20]:
        pct_text = "--" if r["pct"] is None else f"{r['pct']:+.2f}%"
        print(f"{r['rank']:>4} {r['code']:<8}{r['name'][:10]:<12}"
              f"{pct_text:>8}{r['score']:>7.1f} {r.get('advice', ''):<9}  {r['top']}")
    pf = wf.get("portfolio") or {}
    if pf.get("n_dates"):
        print(f"\n样本外Top{pf['top_k']}组合(计{pf.get('cost', 0) * 100:.2f}%往返成本, 剔除涨停): "
              f"累计 {pf['cum']:+.2%} · "
              f"基准 {pf['bench_cum']:+.2%} · 超额 {pf['excess']:+.2%} · "
              f"年化 {_pct(pf['ann'])} · 夏普 {_fmt_num(pf['sharpe'], '.2f')} · "
              f"最大回撤 {pf['mdd']:+.2%} · 胜率 {pf['hit']:.0%} · {pf['n_dates']}期")
    print("\n历史IC使用的是今日成交额股票池, 存在选择/幸存者偏差; 仅供研究, 不构成投资建议。")


def main():
    try:
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass
    p = argparse.ArgumentParser(description="零依赖多因子选股引擎")
    p.add_argument("--selftest", action="store_true", help="离线自检")
    p.add_argument("--market", default="stock",
                   choices=("stock", "etf", "crypto", "us", "all"), help="市场")
    p.add_argument("--limit", type=int, default=300, help="池大小")
    p.add_argument("--lookback", type=int, default=250, help="因子回看交易日")
    p.add_argument("--bars", type=int, default=320, help="抓取日K根数")
    p.add_argument("--horizon", type=int, default=1, choices=(1, 5), help="前瞻收益天数")
    p.add_argument("--threshold", type=float, default=None, help="最低因子得分")
    p.add_argument("--workers", type=int, default=4, help="并发抓取数")
    p.add_argument("--include-st", action="store_true", help="包含ST/退市整理")
    p.add_argument("--include-limit", action="store_true", help="包含当前涨停股")
    p.add_argument("--no-cache", action="store_true", help="不使用磁盘缓存")
    args = p.parse_args()

    if args.selftest:
        raise SystemExit(0 if _run_selftest() else 1)

    result = run_factor_screen(
        limit=max(20, args.limit), lookback=max(80, args.lookback),
        horizon=args.horizon, bars_n=max(120, args.bars),
        exclude_st=not args.include_st,
        exclude_limit_up=not args.include_limit,
        threshold=args.threshold,
        market={"stock": "a", "etf": "etf", "crypto": "crypto",
                "us": "us", "all": "all"}.get(args.market, "a"),
        workers=max(1, args.workers), use_cache=not args.no_cache,
        progress_cb=lambda stage, done, total, msg:
            print(f"[{stage}] {msg}", flush=True))
    _print_live(result)


if __name__ == "__main__":
    main()