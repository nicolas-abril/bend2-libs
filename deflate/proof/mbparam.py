# The member's floor mfl (the program's mb: a distance is good only if
# distance + mb <= pos; a gzip member's reader passes the window position
# its member starts at, as far back as 32768 bytes) as a parameter of the
# proofs about the checked decoder (deflate.bend's *c steps, fast.bend's
# fz_* and fl_*, window.bend's run, slice and the loops between).
#   prog(text, path, arg): appends arg (default mfl) to the calls of those
#     program functions (their mb is their last parameter).
#   generic(text, path): a def whose text says mfl takes +mfl: U32 as its
#     first parameter, and its calls (in this file, or through an import of
#     a converted file) pass mfl first.
#   consumer(text, path, arg): passes arg as mfl to the converted files'
#     defs this file calls (a driver's files: 0).
#   seen(text, path, names, floor): generic, then the named defs take a
#     gzip member's +seen instead (gzip-frame's reader, AMem{seen}).
# Generators pass their output through these; the hand files were
# converted once (python3 mbparam.py MODE FILE [ARG]).
import os
import re
import sys

PROG = {
    "deflate/fast.bend": ["codes", "fl_stop", "fl_out", "fl_in", "fl_try", "fl_inf", "fl_run", "fl_loop",
                          "fz_dent", "fz_dref", "fz_len", "fz_sym", "fz_look", "fz_ref", "fz_loop"],
    "deflate/deflate.bend": ["code_stepc", "sym_stepc", "sym_runc", "len_symc", "len_finc", "len_okc",
                             "dist_symc", "dist_codec", "dist_finc"],
    "deflate/window.bend": ["slice", "sl_huf", "wc_run", "wc_go", "codes_of", "run"],
    "pgzip/seg.bend": ["seg_pre", "seg"],
}
LIBS = os.path.normpath(os.path.join(os.path.dirname(os.path.abspath(__file__)), "..", ".."))
DEF = re.compile(r"^def ([^(\s]+)\(", re.M)
IMP = re.compile(r"^import (\S+) as (\w+)\s*$", re.M)
P = "+mfl: U32"
# a call given its floor by hand (mfl2, 0, the reader's Rr.mem_floor: a
# consumer's def in a converted file) does not make its def take mfl
KEEP = r"(?!(?:mfl\w*|0|Rr\.mem_floor)\b)"


def split_args(t, start):
    """t[start] is just after "(": the argument spans and the closing index"""
    depth, spans, j, a = 0, [], start, start
    while j < len(t):
        c = t[j]
        if c in "([{":
            depth += 1
        elif c in ")]}":
            if depth == 0:
                spans.append((a, j))
                return spans, j
            depth -= 1
        elif c == "," and depth == 0:
            spans.append((a, j))
            a = j + 1
        j += 1
    raise ValueError("unbalanced")


def alt(names):
    return "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True))


def imports(text, path):
    """alias -> path relative to LIBS"""
    d = os.path.dirname(os.path.abspath(path))
    out = {}
    for m in IMP.finditer(text):
        if m.group(1).startswith("."):
            out[m.group(2)] = os.path.relpath(os.path.normpath(os.path.join(d, m.group(1))), LIBS)
    return out


def append_calls(text, pre, names, arg):
    if not names:
        return text
    pat = re.compile(r"(?<![\w.])" + pre + r"(?:" + alt(names) + r")\(")
    ms = [m for m in pat.finditer(text) if text[max(0, m.start() - 4):m.start()] != "def "]
    for m in reversed(ms):
        spans, close = split_args(text, m.end())
        empty = len(spans) == 1 and text[spans[0][0]:spans[0][1]].strip() == ""
        if not empty and text[spans[-1][0]:spans[-1][1]].strip() == arg:
            continue
        text = text[:close] + (arg if empty else ", " + arg) + text[close:]
    return text


def prog(text, path, arg="mfl"):
    for a, f in imports(text, path).items():
        if f in PROG:
            text = append_calls(text, re.escape(a) + r"\.", PROG[f], arg)
    return text


def defs(text):
    ms = list(DEF.finditer(text))
    return [(m.group(1), m.start(), ms[k + 1].start() if k + 1 < len(ms) else len(text)) for k, m in enumerate(ms)]


def needs(rel):
    p = os.path.join(LIBS, rel)
    if not os.path.exists(p):
        return set()
    return {m.group(1) for m in DEF.finditer(open(p).read())
            if open(p).read().startswith("def %s(%s" % (m.group(1), P), m.start())}


def converted(text, path):
    out = {}
    for a, f in imports(text, path).items():
        ns = needs(f)
        if ns:
            out[a] = ns
    return out


def prepend_calls(text, pre, names, arg):
    if not names:
        return text
    # a call already given its floor (mfl, mfl2, 0, ...: a hand-made one) is kept
    p = re.compile(r"(?<![\w.])(?<!def )(" + pre + r"(?:" + alt(names) + r"))\((?!(?:" + re.escape(arg) + r"|mfl\w*|0|Rr\.mem_floor)\b)")
    return p.sub(lambda m: m.group(1) + "(" + arg + ", ", text).replace("(" + arg + ", )", "(" + arg + ")")


def generic(text, path, stop=()):
    imp = converted(text, path)
    body = {n: re.sub(r"(?m)^\s*#.*$", "", text[a:b]) for n, a, b in defs(text)}
    xs = {n for n in body if re.search(r"\bmfl\b", body[n])}

    def calls_any(t):
        ls = xs - set(stop)
        if ls and re.search(r"(?<![\w.])(?:" + alt(ls) + r")\(" + KEEP, t):
            return True
        for a, ns in imp.items():
            if re.search(r"(?<![\w.])" + re.escape(a) + r"\.(?:" + alt(ns) + r")\(" + KEEP, t):
                return True
        return False

    changed = True
    while changed:
        changed = False
        for n in body:
            if n not in xs and calls_any(body[n]):
                xs.add(n)
                changed = True

    def hdr(m):
        n = m.group(1)
        if n not in xs or text.startswith(m.group(0) + P, m.start()):
            return m.group(0)
        return "def %s(%s, " % (n, P)
    text = DEF.sub(hdr, text).replace(P + ", )", P + ")")
    text = prepend_calls(text, "", xs - set(stop), "mfl")
    for a, ns in imp.items():
        text = prepend_calls(text, re.escape(a) + r"\.", ns, "mfl")
    return text


def consumer(text, path, arg="0"):
    for a, ns in converted(text, path).items():
        text = prepend_calls(text, re.escape(a) + r"\.", ns, arg)
    return text


def calls_arity(text, fn, n, f):
    # rewrites the calls of fn with n arguments: their argument list xs
    # becomes f(xs)
    ms = [m for m in re.finditer(r"(?<![\w.])" + re.escape(fn) + r"\(", text) if text[max(0, m.start() - 4):m.start()] != "def "]
    for m in reversed(ms):
        spans, close = split_args(text, m.end())
        if len(spans) != n:
            continue
        xs = [text[a:b] for a, b in spans]
        text = text[:m.end()] + ",".join(f(xs)) + text[close:]
    return text


def seen(text, path, names, floor="Rr.mem_floor(pos, seen)"):
    # A gzip member's reader (gzip-frame/reader.bend's AMem{seen}): the
    # generic pass, then the defs named take +seen: U32 first in place of
    # +mfl (their floor: floor), and their calls pass seen; R4.RM takes
    # seen after its status; an AMem pattern binds seen.
    text = generic(text, path, names)
    out, last = [], 0
    for n, a, b in defs(text):
        out.append(text[last:a])
        blk = text[a:b]
        if n in names:
            h = "def %s(" % n
            blk = blk.replace(h + P + ", ", h, 1).replace(h, h + "+seen: U32, ", 1)
            blk = re.sub(r"\bmfl\b", floor, blk)
        out.append(blk)
        last = b
    text = "".join(out) + text[last:]
    for n in names:
        text = re.sub(r"(?<![\w.])(?<!def )" + re.escape(n) + r"\((?!seen\b)(?:" + re.escape(floor) + r", )?", n + "(seen, ", text)
    text = calls_arity(text, "R4.RM", 18, lambda xs: xs[:7] + [" seen"] + xs[7:])
    return text.replace("case Rr.AMem{}:", "case Rr.AMem{+seen}:").replace("Rr.AMem{}", "Rr.AMem{seen}")


if __name__ == "__main__":
    mode, path = sys.argv[1], sys.argv[2]
    t = open(path).read()
    if mode == "generic":
        t = generic(prog(t, path), path)
    elif mode == "prog":
        t = prog(t, path, *sys.argv[3:])
    else:
        t = consumer(t, path, *sys.argv[3:])
    open(path, "w").write(t)
