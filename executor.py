"""Binance 现货执行器（零依赖，标准库实现）。

安全默认：
  * 默认连接测试网（BINANCE_TESTNET=1）
  * 默认 dry_run=True：只做本地校验/测试单，不真实下单
  * API Key/Secret 只从环境变量读取，绝不写入仓库或配置文件
  * 实盘必须显式传入 live=True 且 allow_live=True

环境变量：
  BINANCE_API_KEY       API Key
  BINANCE_API_SECRET    API Secret
  BINANCE_TESTNET       1=测试网(默认), 0=生产网
  BINANCE_MAX_ORDER_QUOTE   单笔上限 USDT（默认 200）
  BINANCE_MAX_TOTAL_QUOTE   本轮总上限 USDT（默认 1000）
  BINANCE_MAX_ORDERS        本轮最多订单数（默认 5）
  BINANCE_MIN_ORDER_QUOTE   单笔下限 USDT（默认 10）
  FINA_PROXY                可选代理，如 http://127.0.0.1:4780

命令行：
  python executor.py --check
  python executor.py --balances
  python executor.py --rules BTCUSDT
  python executor.py --plan BTC,ETH --amount 200 --orders 2
  python executor.py --execute plan.json --live --yes
"""

import argparse
import hashlib
import hmac
import json
import math
import os
import time
import urllib.error
import urllib.parse
import urllib.request
from dataclasses import dataclass, field

PROD_BASE = "https://api.binance.com"
TEST_BASE = "https://testnet.binance.vision"
# 生产网备用入口: 某个域名被地区限制(451/403)或解析失败时自动切换
PROD_MIRRORS = ("https://api.binance.com", "https://api1.binance.com",
                "https://api2.binance.com", "https://api3.binance.com",
                "https://api4.binance.com")
# 公开行情镜像(不限制地区, 不支持签名接口)
PUBLIC_VISION = "https://data-api.binance.vision"
LOG_FILE = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                        "binance_trades.jsonl")


def _env_float(name, default):
    try:
        return float(os.environ.get(name, default))
    except (TypeError, ValueError):
        return default


def _env_int(name, default):
    try:
        return int(float(os.environ.get(name, default)))
    except (TypeError, ValueError):
        return default


class BinanceError(Exception):
    def __init__(self, code, msg, status=None):
        super().__init__(f"[{code}] {msg}")
        self.code = code
        self.msg = msg
        self.status = status


def _candidate_urls(url, headers):
    """主地址 + 备用域名(仅生产网 Binance 域名生效)。"""
    for base in PROD_MIRRORS + (PUBLIC_VISION,):
        if url.startswith(base + "/"):
            signed = any(k.lower() == "x-mbx-apikey" for k in (headers or {}))
            out = []
            if not signed:
                out.append(PUBLIC_VISION + url[len(base):])
            for mb in PROD_MIRRORS:
                u = mb + url[len(base):]
                if u not in out:
                    out.append(u)
            # 保持原始地址在最前(或有公开镜像时用镜像优先)
            if url not in out:
                out.append(url)
            return out
    return [url]


def _http_once(url, headers, method, timeout):
    req = urllib.request.Request(url, headers=headers or {}, method=method)
    proxy = os.environ.get("FINA_PROXY", "").strip()
    try:
        if proxy:
            opener = urllib.request.build_opener(
                urllib.request.ProxyHandler({"http": proxy, "https": proxy}))
            with opener.open(req, timeout=timeout) as r:
                return r.read()
        with urllib.request.urlopen(req, timeout=timeout) as r:
            return r.read()
    except urllib.error.HTTPError:
        raise
    except urllib.error.URLError:
        # 系统代理不可用时改直连
        opener = urllib.request.build_opener(urllib.request.ProxyHandler({}))
        with opener.open(req, timeout=timeout) as r:
            return r.read()


def _http(url, headers=None, method="GET", timeout=10):
    candidates = _candidate_urls(url, headers)
    last_exc = None
    for i, u in enumerate(candidates):
        try:
            return _http_once(u, headers, method, timeout)
        except urllib.error.HTTPError as e:
            body = e.read().decode("utf-8", "replace")
            try:
                data = json.loads(body)
            except Exception:
                data = {}
            err = BinanceError(data.get("code", e.code),
                               data.get("msg", body[:200]), e.code)
            # 地区限制/网关错误/限流: 换下一个镜像; 业务错误直接抛出
            if e.code in (403, 418, 429, 451, 500, 502, 503, 504) and i + 1 < len(candidates):
                last_exc = err
                continue
            raise err from None
        except Exception as e:
            last_exc = e
            if i + 1 >= len(candidates):
                raise
    if last_exc is not None:
        raise last_exc
    raise BinanceError(-1, "无可用接口地址")


class BinanceClient:
    def __init__(self, api_key=None, api_secret=None, testnet=None,
                 timeout=10, recv_window=5000):
        self.key = (api_key if api_key is not None
                    else os.environ.get("BINANCE_API_KEY", "")).strip()
        self.secret = (api_secret if api_secret is not None
                       else os.environ.get("BINANCE_API_SECRET", "")).strip()
        if testnet is None:
            testnet = os.environ.get("BINANCE_TESTNET", "1") != "0"
        self.testnet = bool(testnet)
        self.base = TEST_BASE if self.testnet else PROD_BASE
        self.timeout = timeout
        self.recv_window = recv_window
        self._offset = 0
        self._info = None
        self._rules = {}
        # 平均成本/已实现盈亏缓存: asset -> pnl_from_trades 结果
        self._cost_cache = {}
        self._cost_all_ts = 0.0

    # ---------- 基础 ----------
    @property
    def can_sign(self):
        return bool(self.key and self.secret)

    def ping(self):
        _http(self.base + "/api/v3/ping", timeout=self.timeout)
        return True

    def sync_time(self):
        raw = _http(self.base + "/api/v3/time", timeout=self.timeout)
        server = json.loads(raw.decode("utf-8", "replace")).get("serverTime")
        if server:
            self._offset = int(server) - int(time.time() * 1000)
        return self._offset

    def _signed(self, method, path, params=None):
        if not self.can_sign:
            raise BinanceError(-1, "缺少 API Key/Secret（请设置环境变量）")
        p = dict(params or {})
        p["timestamp"] = int(time.time() * 1000) + self._offset
        p["recvWindow"] = self.recv_window
        qs = urllib.parse.urlencode(p)
        sig = hmac.new(self.secret.encode(), qs.encode(), hashlib.sha256).hexdigest()
        url = f"{self.base}{path}?{qs}&signature={sig}"
        raw = _http(url, {"X-MBX-APIKEY": self.key}, method=method,
                    timeout=self.timeout)
        return json.loads(raw.decode("utf-8", "replace"))

    # ---------- 行情/规则 ----------
    def ping_public(self):
        return self.ping()

    def server_time(self):
        raw = _http(self.base + "/api/v3/time", timeout=self.timeout)
        return json.loads(raw.decode("utf-8", "replace")).get("serverTime")

    def price(self, symbol):
        q = urllib.parse.urlencode({"symbol": symbol})
        raw = _http(f"{self.base}/api/v3/ticker/price?{q}", timeout=self.timeout)
        return float(json.loads(raw.decode("utf-8", "replace"))["price"])

    def prices(self):
        raw = _http(self.base + "/api/v3/ticker/price", timeout=self.timeout)
        return {x["symbol"]: float(x["price"])
                for x in json.loads(raw.decode("utf-8", "replace"))}

    def exchange_info(self):
        if self._info is not None:
            return self._info
        raw = _http(self.base + "/api/v3/exchangeInfo", timeout=self.timeout)
        self._info = json.loads(raw.decode("utf-8", "replace"))
        return self._info

    def rules(self, symbol):
        symbol = symbol.upper()
        if symbol in self._rules:
            return self._rules[symbol]
        for s in self.exchange_info().get("symbols") or []:
            if s.get("symbol") == symbol:
                f = {x.get("filterType"): x for x in s.get("filters") or []}
                lot = f.get("LOT_SIZE") or {}
                notional = f.get("NOTIONAL") or f.get("MIN_NOTIONAL") or {}
                pricef = f.get("PRICE_FILTER") or {}
                rule = {
                    "symbol": symbol,
                    "status": s.get("status"),
                    "base": s.get("baseAsset"),
                    "quote": s.get("quoteAsset"),
                    "min_qty": float(lot.get("minQty") or 0),
                    "step": float(lot.get("stepSize") or 0),
                    "min_notional": float(notional.get("minNotional") or 0),
                    "tick": float(pricef.get("tickSize") or 0),
                }
                self._rules[symbol] = rule
                return rule
        raise BinanceError(-1121, f"不支持的交易对: {symbol}")

    # ---------- 账户 ----------
    def account(self):
        return self._signed("GET", "/api/v3/account")

    def balances(self, nonzero=True):
        raw = self.account().get("balances") or []
        out = []
        for b in raw:
            free = float(b.get("free") or 0)
            locked = float(b.get("locked") or 0)
            if nonzero and free <= 0 and locked <= 0:
                continue
            out.append({"asset": b.get("asset"), "free": free, "locked": locked})
        return out

    def open_orders(self, symbol=None):
        params = {"symbol": symbol} if symbol else {}
        return self._signed("GET", "/api/v3/openOrders", params)

    def ticker24h(self, symbols):
        """指定交易对的 24h 行情: {symbol: {lastPrice, priceChangePercent, ...}}"""
        symbols = sorted({s for s in symbols if s})
        if not symbols:
            return {}
        q = urllib.parse.urlencode(
            {"symbols": json.dumps(symbols, separators=(",", ":"))})
        raw = _http(f"{self.base}/api/v3/ticker/24hr?{q}", timeout=self.timeout)
        arr = json.loads(raw.decode("utf-8", "replace"))
        return {x.get("symbol"): x for x in arr if isinstance(x, dict)}

    def my_trades(self, symbol, limit=1000, max_pages=5):
        """拉取某交易对成交记录(倒序分页), 用于平均成本/已实现盈亏。"""
        out = []
        from_id = None
        for _ in range(max_pages):
            params = {"symbol": symbol.upper(), "limit": int(limit)}
            if from_id:
                params["fromId"] = from_id
            batch = self._signed("GET", "/api/v3/myTrades", params)
            if not batch:
                break
            out.extend(batch)
            if len(batch) < limit:
                break
            from_id = int(batch[-1].get("id") or 0) + 1
        return out

    @staticmethod
    def pnl_from_trades(trades, price, qty_now):
        """按平均成本法计算已实现/未实现盈亏(忽略手续费与充提)。"""
        qty = 0.0
        cost = 0.0
        realized = 0.0
        for t in sorted(trades, key=lambda x: int(x.get("id") or 0)):
            q = float(t.get("qty") or 0)
            pq = float(t.get("quoteQty") or 0)
            px = float(t.get("price") or 0)
            if t.get("isBuyer"):
                qty += q
                cost += pq
            else:
                sell = min(q, qty)
                if sell > 0 and qty > 0:
                    avg = cost / qty
                    realized += (px - avg) * sell
                    cost -= avg * sell
                    qty -= sell
        avg_cost = cost / qty if qty > 1e-12 else None
        unrealized = ((price - avg_cost) * qty_now
                      if (avg_cost is not None and price is not None) else None)
        pnl_pct = ((price / avg_cost - 1.0) * 100.0
                   if (avg_cost and price and avg_cost > 0) else None)
        return {"avg_cost": avg_cost, "realized": realized,
                "unrealized": unrealized, "pnl_pct": pnl_pct}

    def invalidate_cost_cache(self):
        """成交后调用: 下次刷新重算平均成本/已实现盈亏。"""
        self._cost_cache.clear()
        self._cost_all_ts = 0.0

    def account_overview(self, pnl_top=10, refresh_cost=None, cost_ttl=30.0):
        """账户资产总览: 总市值、24h 盈亏、未实现/已实现盈亏、逐币种明细。

        refresh_cost: True=强制重拉逐笔成交算成本; False=只用缓存;
        None=缓存超过 cost_ttl 秒才重拉。高频刷新(1s)时传 False,
        只拉余额+行情, 单轮约 2 个请求。
        """
        bals = self.balances()
        assets = [b for b in bals if (b["free"] + b["locked"]) > 0]
        syms = [a["asset"] + "USDT" for a in assets if a["asset"] != "USDT"]
        tickers = self.ticker24h(syms) if syms else {}
        rows = []
        for b in assets:
            asset = b["asset"]
            qty = b["free"] + b["locked"]
            if asset == "USDT":
                price, pct = 1.0, 0.0
            else:
                t = tickers.get(asset + "USDT") or {}
                try:
                    price = float(t.get("lastPrice"))
                except (TypeError, ValueError):
                    price = None
                try:
                    pct = float(t.get("priceChangePercent"))
                except (TypeError, ValueError):
                    pct = None
            value = qty * price if price is not None else None
            pnl24 = None
            if value is not None and pct is not None and pct > -100:
                pnl24 = value - value / (1.0 + pct / 100.0)
            rows.append({"asset": asset, "free": b["free"], "locked": b["locked"],
                         "qty": qty, "price": price, "value": value,
                         "pct24": pct, "pnl24": pnl24,
                         "avg_cost": None, "unrealized": None,
                         "realized": None, "pnl_pct": None})
        rows.sort(key=lambda x: x.get("value") or -1, reverse=True)
        if self.can_sign:
            now = time.time()
            need_cost = (refresh_cost is True or
                         (refresh_cost is None and
                          now - self._cost_all_ts >= cost_ttl))
            for r in rows[:max(0, pnl_top)]:
                asset = r["asset"]
                if asset == "USDT" or not r.get("price"):
                    continue
                info = self._cost_cache.get(asset)
                if need_cost:
                    try:
                        trades = self.my_trades(asset + "USDT",
                                                limit=1000, max_pages=3)
                    except Exception:
                        continue
                    if not trades:
                        continue
                    info = self.pnl_from_trades(trades, r["price"], r["qty"])
                    self._cost_cache[asset] = info
                if not info:
                    continue
                avg = info.get("avg_cost")
                r["avg_cost"] = avg
                r["realized"] = info.get("realized")
                if avg:
                    r["unrealized"] = (r["price"] - avg) * r["qty"]
                    r["pnl_pct"] = (r["price"] / avg - 1.0) * 100.0
            if need_cost:
                self._cost_all_ts = now
        total = sum(r["value"] for r in rows if r.get("value") is not None)
        known = [r for r in rows if r.get("value") is not None]
        total24 = sum(r["pnl24"] for r in rows if r.get("pnl24") is not None)
        unreal = sum(r["unrealized"] for r in rows if r.get("unrealized") is not None)
        realized = sum(r["realized"] for r in rows if r.get("realized") is not None)
        return {"rows": rows, "total": total, "known_assets": len(known),
                "pnl24": total24, "unrealized": unreal, "realized": realized,
                "ts": int(time.time() * 1000)}

    def cancel_open_orders(self, symbol):
        return self._signed("DELETE", "/api/v3/openOrders",
                            {"symbol": symbol.upper()})

    # ---------- 下单 ----------
    def order_params(self, symbol, side, quote_qty=None, qty=None,
                     price=None, order_type="MARKET"):
        p = {"symbol": symbol.upper(), "side": side.upper(),
             "type": order_type.upper()}
        if order_type.upper() == "MARKET":
            # 市价用 quoteOrderQty: 直接指定花费/获得的计价币金额
            p["quoteOrderQty"] = f"{float(quote_qty):.8f}"
        else:
            p["quantity"] = f"{float(qty):.8f}"
            p["price"] = f"{float(price):.8f}"
            p["timeInForce"] = "GTC"
        p["newClientOrderId"] = f"fina{int(time.time() * 1000) % 10 ** 10}"
        return p

    def test_order(self, **kwargs):
        return self._signed("POST", "/api/v3/order/test",
                            self.order_params(**kwargs))

    def create_order(self, **kwargs):
        return self._signed("POST", "/api/v3/order",
                            self.order_params(**kwargs))

    def withdraw_disabled_hint(self):
        return "请在币安 API 管理中关闭「允许提现」，只保留「允许现货交易」"


# ---------------------------------------------------------------------------
# 交易计划
# ---------------------------------------------------------------------------

@dataclass
class PlanItem:
    symbol: str
    side: str
    quote: float
    price: float = None
    qty: float = None
    reason: str = ""
    score: float = None
    status: str = "待预检"
    result: dict = field(default_factory=dict)


def _to_symbol(code):
    s = str(code or "").strip().upper()
    if s.startswith("CR:"):
        s = s[3:]
    if s.endswith("USDT"):
        return s
    return s + "USDT"


def risk_limits():
    return {
        "max_order_quote": _env_float("BINANCE_MAX_ORDER_QUOTE", 200.0),
        "max_total_quote": _env_float("BINANCE_MAX_TOTAL_QUOTE", 1000.0),
        "max_orders": _env_int("BINANCE_MAX_ORDERS", 5),
        "min_order_quote": _env_float("BINANCE_MIN_ORDER_QUOTE", 10.0),
    }


def build_plan(client, rows, total_quote, max_orders=5, side="BUY",
               allow_symbols=None, price_map=None, max_order_quote=None):
    """从因子结果行生成币安现货计划。rows 需含 code/score/advice（可选 price）。"""
    limits = risk_limits()
    total_quote = min(float(total_quote), limits["max_total_quote"])
    max_orders = max(1, min(int(max_orders), limits["max_orders"]))
    cap = limits["max_order_quote"]
    if max_order_quote is not None:
        cap = min(float(max_order_quote), cap)
    allow = {x.upper() for x in (allow_symbols or []) if x}
    rows = [r for r in rows if r.get("advice") not in ("回避", "数据不足")]
    rows.sort(key=lambda r: r.get("score") or 0, reverse=True)
    picked = []
    for r in rows:
        sym = _to_symbol(r.get("code") or r.get("symbol"))
        if allow and sym not in allow:
            continue
        picked.append((sym, r))
        if len(picked) >= max_orders:
            break
    plan = []
    if not picked:
        return plan
    slot = total_quote / len(picked)
    for sym, r in picked:
        quote = min(slot, cap)
        quote = math.floor(quote * 100) / 100.0
        if quote < limits["min_order_quote"]:
            continue
        px = (price_map or {}).get(sym) or r.get("price")
        try:
            if px is None:
                px = client.price(sym)
        except Exception:
            px = None
        item = PlanItem(symbol=sym, side=side, quote=quote,
                        price=float(px) if px else None,
                        reason=f"{r.get('advice') or '候选'} 得分{r.get('score') or 0:.1f}",
                        score=r.get("score"))
        if item.price:
            item.qty = quote / item.price
        plan.append(item)
    return plan


def validate_plan(client, plan, live=False):
    """返回问题列表；同时把每项状态标记为好/坏。"""
    issues = []
    limits = risk_limits()
    total = sum(x.quote for x in plan)
    if total > limits["max_total_quote"] + 1e-9:
        issues.append(f"计划总额 {total:.2f} 超过上限 {limits['max_total_quote']:.2f}")
    if len(plan) > limits["max_orders"]:
        issues.append(f"订单数 {len(plan)} 超过上限 {limits['max_orders']}")
    for item in plan:
        item.status = "可执行"
        try:
            rule = client.rules(item.symbol)
        except Exception as e:
            item.status = f"交易对不可用: {e}"
            issues.append(item.status)
            continue
        if rule.get("status") != "TRADING":
            item.status = f"交易对状态 {rule.get('status')}"
            issues.append(item.status)
            continue
        if item.quote < limits["min_order_quote"]:
            item.status = f"低于单笔下限 {limits['min_order_quote']:.0f}U"
            issues.append(item.status)
            continue
        try:
            item.price = client.price(item.symbol)
            item.qty = item.quote / item.price
        except Exception:
            pass
        if rule.get("min_notional") and item.quote < rule["min_notional"]:
            item.status = f"低于交易所最小名义金额 {rule['min_notional']}U"
            issues.append(item.status)
            continue
        if item.price is None:
            item.status = "无价格"
            issues.append(item.status)
    if client.can_sign:
        try:
            acct = client.account()
            free = {b["asset"]: float(b["free"]) for b in acct.get("balances") or []}
            need = total
            have = free.get("USDT", 0.0)
            if have + 1e-9 < need:
                issues.append(f"USDT 可用 {have:.2f} 不足计划总额 {need:.2f}")
        except Exception as e:
            issues.append(f"账户读取失败: {e}")
    else:
        issues.append("未配置 API Key：只能做本地校验，无法测试下单")
    return issues


def _log(record):
    try:
        with open(LOG_FILE, "a", encoding="utf-8") as f:
            f.write(json.dumps(record, ensure_ascii=False) + "\n")
    except Exception:
        pass


def execute_plan(client, plan, live=False, allow_live=False, sleep=0.4):
    """执行计划。默认只发 /order/test（校验），live=True 且 allow_live=True 才真实下单。"""
    if live and not allow_live:
        raise BinanceError(-1, "实盘下单需要显式 allow_live=True")
    results = []
    for item in plan:
        if item.status != "可执行" and item.status != "待预检":
            continue
        kw = dict(symbol=item.symbol, side=item.side,
                  quote_qty=item.quote, order_type="MARKET")
        rec = {"ts": time.strftime("%Y-%m-%d %H:%M:%S"),
               "testnet": client.testnet, "live": bool(live),
               "symbol": item.symbol, "side": item.side, "quote": item.quote}
        try:
            if live:
                resp = client.create_order(**kw)
                item.status = "已提交"
            else:
                resp = client.test_order(**kw)
                item.status = "预检通过"
            item.result = resp
            rec["ok"] = True
            rec["response"] = resp
        except Exception as e:
            item.status = f"失败: {e}"
            rec["ok"] = False
            rec["error"] = str(e)
        _log(rec)
        results.append(rec)
        time.sleep(max(0.0, sleep))
    return results


# ---------------------------------------------------------------------------
# CLI
# ---------------------------------------------------------------------------

def _print_plan(plan):
    print(f"{'交易对':<14}{'方向':<6}{'金额USDT':>10}{'现价':>14}{'预估数量':>16}  依据")
    for x in plan:
        print(f"{x.symbol:<14}{x.side:<6}{x.quote:>10.2f}"
              f"{(x.price or 0):>14.6f}{(x.qty or 0):>16.6f}  {x.reason}")


def main():
    ap = argparse.ArgumentParser(description="Binance 现货执行器（默认测试网/只预检）")
    ap.add_argument("--check", action="store_true", help="检查连接与账户")
    ap.add_argument("--balances", action="store_true", help="查看余额")
    ap.add_argument("--rules", help="查看交易对规则")
    ap.add_argument("--plan", help="生成计划: 逗号分隔币种, 如 BTC,ETH")
    ap.add_argument("--amount", type=float, default=200.0, help="计划总金额 USDT")
    ap.add_argument("--orders", type=int, default=3, help="最多订单数")
    ap.add_argument("--execute", help="执行计划 JSON 文件")
    ap.add_argument("--live", action="store_true", help="实盘下单（默认只测试单）")
    ap.add_argument("--yes", action="store_true", help="跳过实盘确认")
    ap.add_argument("--production", action="store_true", help="使用生产网（默认测试网）")
    args = ap.parse_args()

    client = BinanceClient(testnet=not args.production)
    print(f"网络: {'生产网' if not client.testnet else '测试网'}  "
          f"Key: {'已配置' if client.can_sign else '未配置'}")
    try:
        client.ping()
        client.sync_time()
        print("连接正常")
    except Exception as e:
        print("连接失败:", e)
        return 1

    if args.check:
        try:
            print("USDT余额:", [b for b in client.balances() if b["asset"] == "USDT"])
        except Exception as e:
            print("账户读取失败:", e)
        return 0
    if args.balances:
        try:
            for b in client.balances():
                print(f"{b['asset']:<10} free={b['free']:.8f} locked={b['locked']:.8f}")
        except Exception as e:
            print("账户读取失败:", e)
        return 0
    if args.rules:
        print(client.rules(args.rules))
        return 0
    if args.plan:
        codes = [x.strip() for x in args.plan.split(",") if x.strip()]
        rows = [{"code": c, "advice": "候选", "score": 60.0} for c in codes]
        plan = build_plan(client, rows, args.amount, args.orders)
        _print_plan(plan)
        for x in validate_plan(client, plan):
            print("问题:", x)
        return 0
    if args.execute:
        with open(args.execute, "r", encoding="utf-8") as f:
            data = json.load(f)
        plan = [PlanItem(**{k: v for k, v in x.items()
                            if k in PlanItem.__dataclass_fields__}) for x in data]
        issues = validate_plan(client, plan, live=args.live)
        for x in issues:
            print("问题:", x)
        if any(x.status != "可执行" for x in plan):
            print("存在不可执行项，已停止")
            return 1
        if args.live and not args.yes:
            print("实盘下单需要 --yes 确认")
            return 1
        for r in execute_plan(client, plan, live=args.live,
                              allow_live=args.yes):
            print(r.get("symbol"), "OK" if r.get("ok") else r.get("error"))
        return 0
    ap.print_help()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())