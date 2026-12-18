# The fast loop's proofs on fviewc's cyclic list (floopc, sf3c, sf4c, sf5c):
# a generator run in CYC mode writes the same defs with the reads on the
# cyclic list; these passes put each view on it and keep only what differs
# from the plain file (the rest is called from there).
import re

_NM = re.compile(r"^(?:#[^\n]*\n)*(?:def|type) ([^(<\s]+)")


def blocks(t):
    """the text before the first def, and (name, text) per def / type with
    the comment lines just above it"""
    ls = t.split("\n")
    st = []
    for i, l in enumerate(ls):
        if l.startswith(("def ", "type ")):
            j = i
            while j > 0 and ls[j - 1].startswith("#") and (not st or j - 1 > st[-1]):
                j -= 1
            st.append(j)
    cut = [sum(len(l) + 1 for l in ls[:j]) for j in st] + [len(t)]
    return t[:cut[0]], [(_NM.match(t[cut[k]:cut[k + 1]]).group(1), t[cut[k]:cut[k + 1]]) for k in range(len(st))]


def views(t, LCY):
    """a def with the array's depth d in scope views the cyclic list LCY;
    @RS@ marks the input list where it stays"""
    vs = [("Hb.rview(rs, E, ", f"Hb.rview({LCY}, E, "), ("Fv.WF(rs, E, ", f"Fv.WF({LCY}, E, "), ("INV(rs, E, ", f"INV({LCY}, E, "),
          ("Fv.byt(rs, E, ", f"Fv.byt({LCY}, E, "), ("rs, E, v,", f"{LCY}, E, v,")]
    h, bs = blocks(t)
    out = []
    for n, b in bs:
        sig = next(l for l in b.split("\n") if l.startswith(("def ", "type ")))
        if "+d: Nat," in sig or "+d: Nat)" in sig or "-d: Nat," in sig:
            for a, c in vs:
                b = b.replace(a, c)
        out.append(b.replace("@RS@", "rs"))
    return hfopen(h + "".join(out))


_HF2 = re.compile(r"^( *)case \(\+hf, \+r4\):\n\1  match r4:\n\1    case (\([^\n]*\)):\n\1      ([^\n]*)\n", re.M)
_HF1 = re.compile(r"^( *)case \(\+hf, \+r4\):\n\1  (\(r, [^\n]*), r4\)\)\n", re.M)


def hfopen(t):
    """a state's tuple carries its fuel bound hF after hf (floopc's STT):
    every place that opens it opens one more pair"""
    t = _HF2.sub(lambda m: f"{m[1]}case (+hf, +r4):\n{m[1]}  match r4:\n{m[1]}    case (+hF, +r5):\n{m[1]}      match r5:\n{m[1]}        case {m[2]}:\n{m[1]}          {m[3]}\n", t)
    return _HF1.sub(lambda m: f"{m[1]}case (+hf, +r4):\n{m[1]}  match r4:\n{m[1]}    case (+hF, +r5):\n{m[1]}      {m[2]}, r5))\n", t)


def reuse(t, old, alias, ctors=None):
    """t's defs that are as in old (and use none that are not) are dropped
    and called as alias.NAME; the rest kept. ctors: constructor -> type"""
    ctors = ctors or {}
    h, bs = blocks(t)
    _, ob = blocks(old)
    od = dict(ob)
    names = [n for n, _ in bs]
    txt = dict(bs)

    def refs(s):
        return set(re.findall(r"(?<![\w.])([A-Za-z][\w.]*?)(?=[({<])", s)) | set(re.findall(r"(?<![\w.])([A-Z]\w*)(?![\w.({<])", s))
    keep = {n for n in names if od.get(n) != txt[n]}
    ch = True
    while ch:
        ch = False
        for n in names:
            if n not in keep and any(ctors.get(r, r) in keep for r in refs(txt[n]) if r != n):
                keep.add(n)
                ch = True
    ru = [n for n in names if n not in keep] + [c for c, ty in ctors.items() if ty not in keep]
    body = "".join(txt[n] for n in names if n in keep)
    if ru:
        alt = "|".join(re.escape(n) for n in sorted(ru, key=len, reverse=True))
        body = re.sub(r"(?<![\w.])(" + alt + r")(?=[({<])", alias + r".\1", body)
        tys = [n for n in ru if txt.get(n, "").startswith("type ") or re.search(r"(?m)^(?:#[^\n]*\n)*type ", txt.get(n, ""))]
        if tys:
            body = re.sub(r"(?<![\w.])(" + "|".join(re.escape(n) for n in tys) + r")(?![\w.({<])", alias + r".\1", body)
    return body, keep
