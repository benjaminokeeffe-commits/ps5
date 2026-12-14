#!/usr/bin/env python3
"""
PS5 Pro stock checker and phone notifier (Irish retailers).

Every few minutes it downloads each shop's PS5 Pro product page, works out
whether it is in stock, and sends a push notification to your phone (through
the free "ntfy" app) the moment a page changes to "in stock".

    python ps5_checker.py           keep running and check on a loop
    python ps5_checker.py --test    check every shop once, print what was found,
                                    and send a test notification to your phone
    python ps5_checker.py --once    one round of checks with normal alerts, then exit
                                    (for running from Windows Task Scheduler)

Settings live in config.toml next to this file.
"""
from __future__ import annotations

import argparse
import html as htmllib
import json
import logging
import random
import re
import sys
import time
import urllib.error
import urllib.request
from dataclasses import dataclass
from datetime import datetime
from logging.handlers import RotatingFileHandler
from pathlib import Path
from urllib.parse import urlparse

try:
    import tomllib  # built into Python 3.11 and newer
except ModuleNotFoundError:
    sys.exit("This script needs Python 3.11 or newer. Download it from https://www.python.org/downloads/")

HERE = Path(__file__).resolve().parent
CONFIG_PATH = HERE / "config.toml"
STATE_PATH = HERE / "state.json"
LOG_PATH = HERE / "checker.log"

# ---- Stock states -----------------------------------------------------------
IN_STOCK = "IN_STOCK"          # page says you can buy it
OUT_OF_STOCK = "OUT_OF_STOCK"  # page says you can't
UNKNOWN = "UNKNOWN"            # right page, but no stock wording recognised
BLOCKED = "BLOCKED"            # shop's bot protection or rate limit answered instead
MOVED = "MOVED"                # redirected elsewhere, or page no longer about the product
ERROR = "ERROR"                # network problem, timeout or server fault
FAILURE_STATES = {BLOCKED, MOVED, ERROR}

LABELS = {
    IN_STOCK: "IN STOCK",
    OUT_OF_STOCK: "out of stock",
    UNKNOWN: "unknown",
    BLOCKED: "blocked by shop",
    MOVED: "page moved",
    ERROR: "error",
}

# Wording that means "out of stock" on almost any shop page (checked last).
GENERIC_OUT_OF_STOCK = [
    r"out of stock",
    r"sold out",
    r"currently unavailable",
    r"temporarily unavailable",
    r"no longer available",
    r"product not available",
]

# Pages that bot-protection services show instead of the real page.
BLOCK_MARKERS = [
    "just a moment...", "cf-chl", "challenge-platform", "attention required! | cloudflare",
    "access denied", "pardon our interruption", "are you a robot", "px-captcha",
    "request unsuccessful. incapsula", "verify you are human",
    # Amazon's robot check
    "enter the characters you see below", "not a robot", "/errors/validatecaptcha",
    "api-services-support@amazon.com",
]

# Default check that the page is really about the PS5 Pro.
DEFAULT_MUST_CONTAIN = r"(PS5|PlayStation\W{0,3}5)\W{0,3}Pro"

BROWSER_HEADERS = {
    "User-Agent": ("Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 "
                   "(KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36"),
    "Accept": "text/html,application/xhtml+xml,application/xml;q=0.9,*/*;q=0.8",
    "Accept-Language": "en-IE,en-GB;q=0.9,en;q=0.8",
}

log = logging.getLogger("ps5")


# =============================================================================
# Fetching pages
# =============================================================================
@dataclass
class Page:
    status_code: int
    final_url: str
    text: str


class Fetcher:
    """Downloads pages. Uses curl_cffi if installed, because it presents itself
    to the shop exactly like Google Chrome does, which gets past most bot
    protection. Falls back to Python's built-in downloader otherwise."""

    def __init__(self, timeout: int = 25):
        self.timeout = timeout
        self.session = None
        self.engine = "Python built-in (install curl_cffi for fewer blocks)"
        try:
            from curl_cffi import requests as cffi_requests
            self.session = cffi_requests.Session(impersonate="chrome")
            self.engine = "curl_cffi (looks like Chrome to the shops)"
        except Exception:
            self.session = None

    def get(self, url: str) -> Page:
        if self.session is not None:
            r = self.session.get(url, timeout=self.timeout, allow_redirects=True,
                                 headers={"Accept-Language": BROWSER_HEADERS["Accept-Language"]})
            return Page(r.status_code, str(r.url), r.text)
        req = urllib.request.Request(url, headers=BROWSER_HEADERS)
        try:
            with urllib.request.urlopen(req, timeout=self.timeout) as resp:
                charset = resp.headers.get_content_charset() or "utf-8"
                return Page(resp.status, resp.geturl(), resp.read().decode(charset, "replace"))
        except urllib.error.HTTPError as e:
            body = e.read().decode("utf-8", "replace") if e.fp else ""
            return Page(e.code, url, body)


# =============================================================================
# Reading stock status from a page
# =============================================================================
@dataclass
class Result:
    status: str
    price: float | None = None
    reason: str = ""


def _availability_word(value) -> str | None:
    """Turn 'https://schema.org/InStock', 'instock', 'oos', 'out of stock' etc.
    into one of our states (or None if not recognised)."""
    if value is None:
        return None
    word = re.sub(r"[^a-z]", "", str(value).rsplit("/", 1)[-1].lower())
    if word in {"instock", "limitedavailability", "onlineonly", "instoreonly",
                "preorder", "presale", "backorder", "availablefororder", "available"}:
        return IN_STOCK
    if word in {"outofstock", "oos", "soldout", "discontinued", "unavailable", "notavailable"}:
        return OUT_OF_STOCK
    return None


def _to_price(value) -> float | None:
    if value is None:
        return None
    m = re.search(r"\d[\d.,]*", str(value))
    if not m:
        return None
    s = m.group(0).rstrip(".,")
    if re.fullmatch(r"\d{1,3}(?:\.\d{3})*,\d{2}", s):    # 1.234,56 or 899,99 (continental style)
        s = s.replace(".", "").replace(",", ".")
    else:                                                # 1,234.56 or 899.99
        s = s.replace(",", "")
    try:
        return float(s)
    except ValueError:
        return None


def _iter_nodes(obj):
    if isinstance(obj, dict):
        yield obj
        for v in obj.values():
            yield from _iter_nodes(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from _iter_nodes(v)


LD_JSON_RE = re.compile(r"<script[^>]+type=[\"']application/ld\+json[\"'][^>]*>(.*?)</script>", re.I | re.S)


def from_json_ld(raw: str) -> Result | None:
    """Most shops embed a block of machine-readable product data (schema.org
    "JSON-LD") that states availability and price. Read the first product's."""
    for block in LD_JSON_RE.findall(raw):
        block = block.strip().removeprefix("<!--").removesuffix("-->").strip()
        try:
            data = json.loads(block)
        except Exception:
            continue
        for node in _iter_nodes(data):
            types = node.get("@type")
            types = [str(t).lower() for t in (types if isinstance(types, list) else [types])]
            if "product" not in types:
                continue
            offers = node.get("offers")
            offer_list = []
            for o in (offers if isinstance(offers, list) else [offers]):
                if isinstance(o, dict):
                    offer_list.append(o)
                    if isinstance(o.get("offers"), list):  # AggregateOffer
                        offer_list.extend(x for x in o["offers"] if isinstance(x, dict))
            for o in offer_list:
                status = _availability_word(o.get("availability"))
                if status:
                    price = _to_price(o.get("price") or o.get("lowPrice"))
                    word = str(o.get("availability")).rsplit("/", 1)[-1]
                    return Result(status, price, f'shop product data says "{word}"')
    return None


META_TAG_RE = re.compile(r"<meta\b[^>]*>", re.I)
ATTR_RE = re.compile(r"([\w:.-]+)\s*=\s*(?:\"([^\"]*)\"|'([^']*)'|([^\s>]+))")


def meta_tags(raw: str) -> dict[str, str]:
    found: dict[str, str] = {}
    for tag in META_TAG_RE.findall(raw):
        attrs = {m.group(1).lower(): (m.group(2) or m.group(3) or m.group(4) or "")
                 for m in ATTR_RE.finditer(tag)}
        key = attrs.get("property") or attrs.get("name") or attrs.get("itemprop")
        if key and "content" in attrs:
            found.setdefault(key.lower(), htmllib.unescape(attrs["content"]).strip())
    return found


def price_from_meta(meta: dict[str, str]) -> float | None:
    for key in ("product:price:amount", "og:price:amount", "price"):
        if key in meta:
            p = _to_price(meta[key])
            if p:
                return p
    return None


SAP_STOCK_RE = re.compile(
    r"stockLevelStatus(?:\"|&q;|&quot;|\\\")?\s*:\s*(?:\"|&q;|&quot;|\\\")?(inStock|lowStock|outOfStock)", re.I)
SCHEMA_URL_RE = re.compile(
    r"schema\.org/(InStock|OutOfStock|SoldOut|PreOrder|PreSale|BackOrder|"
    r"LimitedAvailability|InStoreOnly|OnlineOnly|Discontinued)\b")


def from_structured(raw: str) -> Result | None:
    """Machine-readable stock data, most reliable first."""
    meta = meta_tags(raw)
    meta_price = price_from_meta(meta)

    r = from_json_ld(raw)
    if r:
        r.price = r.price or meta_price
        return r
    for key in ("og:availability", "product:availability", "availability"):
        status = _availability_word(meta.get(key))
        if status:
            return Result(status, meta_price, f'page tag {key} = "{meta[key]}"')
    m = SAP_STOCK_RE.search(raw)
    if m:
        status = OUT_OF_STOCK if m.group(1).lower() == "outofstock" else IN_STOCK
        return Result(status, meta_price, f'shop stock field = "{m.group(1)}"')
    m = SCHEMA_URL_RE.search(raw)
    if m:
        return Result(_availability_word(m.group(1)), meta_price, f'page marked "{m.group(1)}"')
    return None


def visible_text(raw: str) -> str:
    """Roughly the words a person sees: drop scripts, styles and tags."""
    t = re.sub(r"(?is)<(script|style|noscript|template|svg)\b.*?</\1\s*>", " ", raw)
    t = re.sub(r"(?s)<!--.*?-->", " ", t)
    t = re.sub(r"(?s)<[^>]+>", " ", t)
    return re.sub(r"\s+", " ", htmllib.unescape(t)).strip()


def _first_match(patterns, text):
    for p in patterns:
        m = re.search(p, text, re.I | re.S)
        if m:
            s, e = max(0, m.start() - 35), min(len(text), m.end() + 35)
            snippet = text[s:e].strip()
            if len(snippet) > 160:
                snippet = snippet[:157] + "..."
            return p, snippet
    return None


def expected_id(url: str) -> str | None:
    """The product number in the shop link (e.g. 244166), used to spot redirects."""
    nums = re.findall(r"\d{5,}", urlparse(url).path)
    return max(nums, key=len) if nums else None


def classify(page: Page, retailer: dict) -> Result:
    raw = page.text or ""
    low = raw.lower()
    code = page.status_code

    if code in (403, 429, 503):
        return Result(BLOCKED, reason=f"shop replied HTTP {code} (bot protection or too many requests)")
    if code in (404, 410):
        return Result(MOVED, reason=f"shop replied HTTP {code} (page not found)")
    if code >= 400:
        return Result(ERROR, reason=f"shop replied HTTP {code}")

    must = retailer.get("must_contain", DEFAULT_MUST_CONTAIN)
    if must and not re.search(must, raw, re.I):
        if any(mk in low for mk in BLOCK_MARKERS):
            return Result(BLOCKED, reason="got a bot-check page instead of the product page")
        return Result(MOVED, reason="page no longer mentions the PS5 Pro")

    want = retailer.get("expect_in_url") or expected_id(retailer["url"])
    final_path = urlparse(page.final_url).path
    if want and want not in page.final_url:
        return Result(MOVED, reason=f"redirected to {final_path or '/'} (product probably delisted)")
    if final_path in ("", "/"):
        return Result(MOVED, reason="redirected to the shop's home page")

    text = visible_text(raw)
    res = stock_status(raw, text, retailer)

    if res.price is None and retailer.get("price_regex"):
        m = re.search(retailer["price_regex"], raw, re.I | re.S)
        if m:
            res.price = _to_price(m.group(1) if m.groups() else m.group(0))

    # "Normal retail" check, e.g. Amazon: only count it if the shop itself is the seller,
    # not a marketplace seller charging a mark-up.
    if res.status == IN_STOCK and retailer.get("sold_by_text"):
        if not _first_match(retailer["sold_by_text"], text):
            return Result(OUT_OF_STOCK, res.price,
                          "on sale only from marketplace sellers, not the shop itself")
        res.reason += " - sold by the shop itself"
    return res


def stock_status(raw: str, text: str, retailer: dict) -> Result:
    structured = from_structured(raw)
    if structured:
        return structured
    price = price_from_meta(meta_tags(raw))
    hit = _first_match(retailer.get("in_stock_text", []), text)
    if hit:
        return Result(IN_STOCK, price, f'page says "{hit[1]}"')
    hit = _first_match(retailer.get("out_of_stock_text", []), text) or _first_match(GENERIC_OUT_OF_STOCK, text)
    if hit:
        return Result(OUT_OF_STOCK, price, f'page says "{hit[1]}"')
    return Result(UNKNOWN, price, "no stock wording recognised on the page")


def check(fetcher: Fetcher, retailer: dict) -> Result:
    try:
        page = fetcher.get(retailer["url"])
    except Exception as e:
        return Result(ERROR, reason=f"{type(e).__name__}: {str(e)[:150]}")
    try:
        return classify(page, retailer)
    except Exception as e:  # never let one odd page stop the checker
        return Result(ERROR, reason=f"could not read page ({type(e).__name__}: {e})")


# =============================================================================
# Notifications
# =============================================================================
class Notifier:
    def __init__(self, cfg: dict):
        n = cfg.get("notify", {})
        self.server = n.get("ntfy_server", "https://ntfy.sh").rstrip("/")
        self.topic = n.get("ntfy_topic", "").strip()
        self.beep = bool(n.get("desktop_beep", True))

    def send(self, title: str, message: str, priority: int = 3,
             tags: list[str] | None = None, click: str | None = None) -> bool:
        log.info("NOTIFY [%s] %s - %s", priority, title, message.replace("\n", " | "))
        if not self.topic:
            log.warning("No ntfy_topic set in config.toml, so nothing was sent to your phone.")
            return False
        payload = {"topic": self.topic, "title": title, "message": message,
                   "priority": priority, "tags": tags or []}
        if click:
            payload["click"] = click
            payload["actions"] = [{"action": "view", "label": "Open shop page", "url": click}]
        req = urllib.request.Request(self.server, data=json.dumps(payload).encode("utf-8"),
                                     headers={"Content-Type": "application/json"}, method="POST")
        try:
            with urllib.request.urlopen(req, timeout=15) as resp:
                return 200 <= resp.status < 300
        except Exception as e:
            log.error("Could not send the phone notification: %s", e)
            return False

    def desktop_alarm(self):
        if not self.beep:
            return
        try:
            import winsound
            for _ in range(6):
                winsound.Beep(1200, 250)
                time.sleep(0.1)
        except Exception:
            print("\a", end="", flush=True)


# =============================================================================
# Main loop
# =============================================================================
def load_config() -> dict:
    if not CONFIG_PATH.exists():
        sys.exit(f"Can't find {CONFIG_PATH.name}. It must be in the same folder as this script.")
    try:
        with open(CONFIG_PATH, "rb") as f:
            cfg = tomllib.load(f)
    except tomllib.TOMLDecodeError as e:
        sys.exit(f"There's a typing mistake in config.toml: {e}")
    retailers = [r for r in cfg.get("retailer", []) if r.get("enabled", True) and r.get("url")]
    if not retailers:
        sys.exit("No shops are switched on in config.toml (enabled = true with a url).")
    for r in retailers:
        for key in ("in_stock_text", "out_of_stock_text", "must_contain", "sold_by_text", "price_regex"):
            pats = r.get(key, [])
            for p in ([pats] if isinstance(pats, str) else pats):
                try:
                    re.compile(p)
                except re.error as e:
                    sys.exit(f'In config.toml, shop "{r["name"]}", {key}: "{p}" is not a valid pattern ({e}).')
    cfg["_retailers"] = retailers
    return cfg


def load_state() -> dict:
    try:
        return json.loads(STATE_PATH.read_text(encoding="utf-8"))
    except Exception:
        return {"shops": {}}


def save_state(state: dict):
    tmp = STATE_PATH.with_suffix(".tmp")
    tmp.write_text(json.dumps(state, indent=2), encoding="utf-8")
    tmp.replace(STATE_PATH)


def euro(p: float | None) -> str:
    return f"€{p:,.2f}" if p else "price n/a"


def minutes_since(iso: str | None) -> float:
    if not iso:
        return 1e9
    try:
        return (datetime.now() - datetime.fromisoformat(iso)).total_seconds() / 60
    except ValueError:
        return 1e9


def summary_lines(retailers, state) -> str:
    lines = []
    for r in retailers:
        s = state["shops"].get(r["name"], {})
        if s.get("status"):
            label = f'{LABELS[s["status"]]} ({euro(s.get("price"))})'
        elif s.get("last_problem"):
            label = "can't check - " + s["last_problem"].split(":")[0]
        else:
            label = "not checked yet"
        if s.get("status") and s.get("fails"):
            label += f' - last {s["fails"]} check(s) failed'
        lines.append(f'{r["name"]}: {label}')
    return "\n".join(lines)


def handle_result(r: dict, res: Result, state: dict, cfg: dict, notifier: Notifier):
    """Compare with the last known status and send whatever alert is due."""
    name, url = r["name"], r["url"]
    now = datetime.now().isoformat(timespec="seconds")
    shop = state["shops"].setdefault(name, {"status": None, "fails": 0})
    prev = shop.get("status")
    fail_limit = int(cfg.get("check", {}).get("failure_alert_after", 10))
    max_price = float(r.get("max_price_eur", cfg.get("notify", {}).get("max_price_eur", 0)) or 0)

    if res.status in FAILURE_STATES:
        shop["fails"] = shop.get("fails", 0) + 1
        shop["last_problem"] = f"{LABELS[res.status]}: {res.reason}"
        if shop["fails"] == fail_limit:
            mins = (fail_limit * float(cfg.get("check", {}).get("interval_minutes", 3))
                    * int(r.get("check_every_rounds", 1)))
            notifier.send(f"Can't check {name}",
                          f"The last {fail_limit} checks (about {mins:.0f} min) failed: {LABELS[res.status]}. "
                          f"{res.reason}. You won't get alerts for this shop until it recovers.",
                          priority=3, tags=["warning"], click=url)
            shop["fail_alerted"] = True
        return

    if shop.get("fail_alerted"):
        notifier.send(f"{name} check working again", "Back to normal.", priority=2, tags=["white_check_mark"])
    shop.update(fails=0, fail_alerted=False, price=res.price or shop.get("price"), reason=res.reason)

    if res.status == IN_STOCK and prev != IN_STOCK:
        if max_price and res.price and res.price > max_price:
            notifier.send(f"PS5 Pro in stock at {name}, but {euro(res.price)}",
                          f"That's above your {euro(max_price)} limit. Tap to look anyway.",
                          priority=3, tags=["moneybag"], click=url)
        elif minutes_since(shop.get("last_in_alert")) >= 5:
            notifier.send(f"PS5 Pro IN STOCK at {name}",
                          f"{euro(res.price)}. Tap to open the page and buy.\n({res.reason})",
                          priority=5, tags=["rotating_light", "video_game"], click=url)
            notifier.desktop_alarm()
            shop["last_in_alert"] = now
        shop["in_since"] = now
    elif res.status == UNKNOWN and prev == OUT_OF_STOCK:
        if minutes_since(shop.get("last_maybe_alert")) >= 30:
            notifier.send(f"PS5 Pro: check {name} now",
                          "The 'out of stock' wording has gone from the page, but I couldn't confirm "
                          "it's in stock. Worth a quick look.",
                          priority=4, tags=["eyes"], click=url)
            notifier.desktop_alarm()
            shop["last_maybe_alert"] = now
    elif res.status == OUT_OF_STOCK and prev == IN_STOCK:
        mins = minutes_since(shop.get("in_since"))
        lasted = f" (it was in stock for about {mins:.0f} min)" if mins < 1e8 else ""
        notifier.send(f"{name} sold out again", f"Back to out of stock{lasted}.", priority=2, tags=["x"])

    if res.status != prev:
        shop["changed_at"] = now
    shop["status"] = res.status


def run_round(fetcher, retailers, state, cfg, notifier, verbose=False, round_no=0) -> list[tuple[dict, Result]]:
    results = []
    if not verbose:  # some shops (Amazon) are only checked every Nth round, to stay gentle
        retailers = [r for r in retailers if round_no % max(1, int(r.get("check_every_rounds", 1))) == 0]
    for i, r in enumerate(retailers):
        if i:
            time.sleep(random.uniform(2, 6))  # spread requests out a little
        res = check(fetcher, r)
        results.append((r, res))
        if verbose:
            print(f'\n  {r["name"]}\n    status : {LABELS[res.status]}\n    price  : {euro(res.price)}'
                  f'\n    why    : {res.reason}')
        else:
            handle_result(r, res, state, cfg, notifier)
    if not verbose:
        line = " | ".join(f'{r["name"]}: {LABELS[res.status]}' + (f" {euro(res.price)}" if res.price else "")
                          for r, res in results)
        log.info(line)
    return results


def maybe_heartbeat(state, cfg, notifier, retailers):
    hour = int(cfg.get("notify", {}).get("daily_heartbeat_hour", 9))
    now = datetime.now()
    today = now.date().isoformat()
    if 0 <= hour <= 23 and now.hour == hour and state.get("last_heartbeat") != today:
        notifier.send("PS5 Pro checker: still running", summary_lines(retailers, state),
                      priority=2, tags=["heartbeat"])
        state["last_heartbeat"] = today


def setup_logging():
    log.setLevel(logging.INFO)
    fmt = logging.Formatter("%(asctime)s  %(message)s", datefmt="%d %b %H:%M:%S")
    console = logging.StreamHandler(sys.stdout)
    console.setFormatter(fmt)
    logfile = RotatingFileHandler(LOG_PATH, maxBytes=1_000_000, backupCount=2, encoding="utf-8")
    logfile.setFormatter(fmt)
    log.addHandler(console)
    log.addHandler(logfile)


def main():
    ap = argparse.ArgumentParser(description="PS5 Pro stock checker and phone notifier")
    ap.add_argument("--test", action="store_true", help="check each shop once, print results, send a test notification")
    ap.add_argument("--once", action="store_true", help="one round with normal alerts, then exit")
    args = ap.parse_args()

    try:  # Windows consoles sometimes choke on the euro sign
        sys.stdout.reconfigure(encoding="utf-8")
    except Exception:
        pass

    cfg = load_config()
    retailers = cfg["_retailers"]
    notifier = Notifier(cfg)
    fetcher = Fetcher()

    if args.test:
        console = logging.StreamHandler(sys.stdout)
        console.setLevel(logging.WARNING)
        log.addHandler(console)
        print(f"Page downloader: {fetcher.engine}")
        print(f"Checking {len(retailers)} shop page(s)...")
        run_round(fetcher, retailers, {"shops": {}}, cfg, notifier, verbose=True)
        print("\nSending a test notification to ntfy topic:", notifier.topic or "(none set)")
        ok = notifier.send("PS5 Pro checker test", "If you can read this on your phone, alerts are working.",
                           priority=3, tags=["tada"])
        print("Sent. Check your phone." if ok else "Sending failed - see the message above.")
        return

    setup_logging()
    state = load_state()
    state.setdefault("shops", {})
    interval = max(1.0, float(cfg.get("check", {}).get("interval_minutes", 3)))

    if args.once:
        state["round"] = state.get("round", -1) + 1
        run_round(fetcher, retailers, state, cfg, notifier, round_no=state["round"])
        maybe_heartbeat(state, cfg, notifier, retailers)
        save_state(state)
        return

    log.info("PS5 Pro checker started: %d page(s), every ~%g min, using %s. Press Ctrl+C to stop.",
             len(retailers), interval, fetcher.engine)
    first = True
    try:
        round_no = 0
        while True:
            run_round(fetcher, retailers, state, cfg, notifier, round_no=round_no)
            round_no += 1
            if first:
                notifier.send("PS5 Pro checker started",
                              f"Watching {len(retailers)} page(s) every ~{interval:g} min.\n"
                              + summary_lines(retailers, state), priority=2, tags=["video_game"])
                for r in retailers:
                    if state["shops"].get(r["name"], {}).get("status") == UNKNOWN:
                        log.warning('%s: no stock wording recognised - see "UNKNOWN" in the README.', r["name"])
                first = False
            maybe_heartbeat(state, cfg, notifier, retailers)
            save_state(state)
            time.sleep(interval * 60 * random.uniform(0.85, 1.15))
    except KeyboardInterrupt:
        save_state(state)
        log.info("Stopped.")


if __name__ == "__main__":
    main()
