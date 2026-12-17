# The view's extra bytes past the input's end as a parameter xb (wrun's ew:
# the window is viewed to N + xb at the input's end, the whole input to
# |z| + xb). The generic files (wrun, whuf, weof, wvb, wstep) take +xb (and
# +hxb: xb <= 16, where the reader's place at the input's end is bounded:
# weof's EPH/EPS, wvb's EWL) as their first parameters; the deflate
# driver's files (wdi, wdrv, wfill, wdv, wtop, wtop2) use xb = 16.
#   generic(text, own): adds the parameters to the defs that need them and
#     the arguments to their calls (own: the defs of this file seeded with
#     hxb; needs are read from the generic files it imports).
#   consumer(text): passes 16n (and {==}) to the generic files' defs.
# gen_wstep.py and gen_wdv.py pass their output through this; the hand
# files were converted once (python3 xparam.py FILE...).
import os
import re
import sys

DIR = os.path.dirname(os.path.abspath(__file__))
GENERIC = ["wrun.bend", "whuf.bend", "weof.bend", "wvb.bend", "wstep.bend"]
HX = "+hxb: {Nat.is_lt(16n, xb) == False{} : Bool}"
DEF = re.compile(r"^def ([^(\s]+)\(", re.M)


def defs(text):
    """(name, start, end) of each top-level def"""
    ms = list(DEF.finditer(text))
    return [(m.group(1), m.start(), ms[k + 1].start() if k + 1 < len(ms) else len(text)) for k, m in enumerate(ms)]


def needs(path):
    """the defs of a converted file taking xb, hxb"""
    text = open(os.path.join(DIR, path)).read()
    xs, hs = set(), set()
    for m in DEF.finditer(text):
        line = text[m.start():text.index("\n", m.start())]
        line = line.replace("(+mfl: U32, ", "(", 1)  # mbparam.py's floor, before xb
        if line.startswith("def %s(+xb: Nat" % m.group(1)):
            xs.add(m.group(1))
            if "+hxb:" in line:
                hs.add(m.group(1))
    return xs, hs


def imports(text):
    """alias -> (xs, hs) for the generic files imported"""
    out = {}
    for m in re.finditer(r"^import \./(\w+\.bend) as (\w+)$", text, re.M):
        if m.group(1) in GENERIC:
            out[m.group(2)] = needs(m.group(1))
    return out


def alt(names):
    return "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True))


def calls(text, pre, names, arg, look):
    if not names:
        return text
    p = re.compile(r"(?<![\w.])(" + pre + "(?:" + alt(names) + r"))\((?!" + look + r")")
    return p.sub(lambda m: m.group(1) + "(" + arg, text)


def rewrite(text, groups, look):
    """groups: (prefix regex, names, argument text)"""
    for pre, names, arg in groups:
        text = calls(text, pre, names, arg, look)
    return text


def generic(text, own_hx=()):
    imp = imports(text)
    ds = defs(text)
    body = {n: text[a:b] for n, a, b in ds}
    xs = {n for n in body if re.search(r"\bxb\b", body[n])} | set(own_hx)
    hs = set(own_hx)

    def calls_any(t, names, key):
        if names and re.search(r"(?<![\w.])(?:" + alt(names) + r")\(", t):
            return True
        for a, (ex, eh) in imp.items():
            ns = ex if key == "x" else eh
            if ns and re.search(r"(?<![\w.])" + a + r"\.(?:" + alt(ns) + r")\(", t):
                return True
        return False

    changed = True
    while changed:
        changed = False
        for n in body:
            if n not in hs and calls_any(body[n], hs, "h"):
                hs.add(n)
                changed = True
            if n not in xs and (n in hs or calls_any(body[n], xs, "x")):
                xs.add(n)
                changed = True
    xs |= hs
    # def lines
    def hdr(m):
        n = m.group(1)
        if n not in xs:
            return m.group(0)
        ps = "+xb: Nat, " + (HX + ", " if n in hs else "")
        return "def %s(%s" % (n, ps)
    text = DEF.sub(hdr, text)
    text = text.replace("+xb: Nat, )", "+xb: Nat)").replace(HX + ", )", HX + ")")
    groups = [("", hs, "xb, hxb, "), ("", xs - hs, "xb, ")]
    for a, (ex, eh) in imp.items():
        groups += [(a + r"\.", eh, "xb, hxb, "), (a + r"\.", ex - eh, "xb, ")]
    text = rewrite(text, groups, r"xb, |\+xb")
    return text.replace("(xb, )", "(xb)").replace("(xb, hxb, )", "(xb, hxb)")


def consumer(text):
    groups = []
    for a, (ex, eh) in imports(text).items():
        groups += [(a + r"\.", eh, "16n, {==}, "), (a + r"\.", ex - eh, "16n, ")]
    return rewrite(text, groups, r"16n, ")


if __name__ == "__main__":
    # one-off conversion: python3 xparam.py generic FILE [HXSEED...] | consumer FILE
    mode, path = sys.argv[1], sys.argv[2]
    t = open(path).read()
    t = generic(t, sys.argv[3:]) if mode == "generic" else consumer(t)
    open(path, "w").write(t)
