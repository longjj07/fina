"""SQLite 增量缓存（零依赖，stdlib sqlite3）。

用途：日K、昨日指标、资金流等按 symbol 行级读写，避免每次把几 MB 的
JSON 全量重写；WAL 模式下并发读更稳定，进程异常退出也不易损坏。

表结构：
  rows(cache TEXT, key TEXT, ts REAL, data TEXT, PRIMARY KEY(cache, key))
  meta(k TEXT PRIMARY KEY, v TEXT)
"""

import json
import os
import sqlite3
import threading
import time

DB_PATH = os.path.join(os.path.dirname(os.path.abspath(__file__)),
                       "fina_cache.db")

_LOCK = threading.RLock()
_CONN = None


def _conn():
    global _CONN
    if _CONN is None:
        c = sqlite3.connect(DB_PATH, timeout=8, check_same_thread=False)
        try:
            c.execute("PRAGMA journal_mode=WAL")
            c.execute("PRAGMA synchronous=NORMAL")
        except sqlite3.DatabaseError:
            pass
        c.execute("CREATE TABLE IF NOT EXISTS rows("
                  "cache TEXT, key TEXT, ts REAL, data TEXT, "
                  "PRIMARY KEY(cache, key))")
        c.execute("CREATE TABLE IF NOT EXISTS meta("
                  "k TEXT PRIMARY KEY, v TEXT)")
        _CONN = c
    return _CONN


def put(cache, key, obj, ts=None):
    with _LOCK:
        _conn().execute(
            "INSERT OR REPLACE INTO rows(cache, key, ts, data) VALUES(?,?,?,?)",
            (cache, str(key), time.time() if ts is None else float(ts),
             json.dumps(obj, ensure_ascii=False, separators=(",", ":"))))
        _conn().commit()


def put_many(cache, items, ts=None):
    """items: {key: obj}；一次事务写入。"""
    if not items:
        return
    now = time.time() if ts is None else float(ts)
    with _LOCK:
        _conn().executemany(
            "INSERT OR REPLACE INTO rows(cache, key, ts, data) VALUES(?,?,?,?)",
            [(cache, str(k), now,
              json.dumps(v, ensure_ascii=False, separators=(",", ":")))
             for k, v in items.items()])
        _conn().commit()


def get(cache, key):
    with _LOCK:
        row = _conn().execute(
            "SELECT ts, data FROM rows WHERE cache=? AND key=?",
            (cache, str(key))).fetchone()
    if not row:
        return None
    try:
        return {"ts": row[0], "data": json.loads(row[1])}
    except (TypeError, ValueError):
        return None


def load_all(cache):
    """{key: {"ts": ..., "data": ...}}"""
    with _LOCK:
        rows = _conn().execute(
            "SELECT key, ts, data FROM rows WHERE cache=?", (cache,)).fetchall()
    out = {}
    for key, ts, data in rows:
        try:
            out[key] = {"ts": ts, "data": json.loads(data)}
        except (TypeError, ValueError):
            continue
    return out


def prune(cache, keep_seconds):
    cutoff = time.time() - float(keep_seconds)
    with _LOCK:
        _conn().execute("DELETE FROM rows WHERE cache=? AND ts<?",
                        (cache, cutoff))
        _conn().commit()


def meta_get(key, default=None):
    with _LOCK:
        row = _conn().execute("SELECT v FROM meta WHERE k=?",
                              (str(key),)).fetchone()
    if not row:
        return default
    try:
        return json.loads(row[0])
    except (TypeError, ValueError):
        return default


def meta_set(key, value):
    with _LOCK:
        _conn().execute("INSERT OR REPLACE INTO meta(k, v) VALUES(?,?)",
                        (str(key), json.dumps(value, ensure_ascii=False)))
        _conn().commit()