#!/usr/bin/env python3
"""Tree-shakes proofs written for bend3 (cobol-bend3's ARRAY.bend and what it
imports) into one standalone file for bend2.

Every definition is renamed TAG.name after its module, references are
rewritten to match, and the reachable ones are emitted in dependency order.
A law stated in a LAWS file and proven as `def Laws.x` in a PROOF file
becomes `law TAG.x` followed by `def TAG.x`.

    python3 proof/shake.py ROOT... > proof/array.bend
"""
import re
import sys
from collections import OrderedDict

HOME = "/Users/macolas/Software"
MODS = OrderedDict([
    ("Mach", HOME + "/bend3/mach.bend"),
    ("C1", HOME + "/bend3/PROOF/C1.bend"),
    ("C2", HOME + "/bend3/PROOF/C2.bend"),
    ("C4", HOME + "/bend3/PROOF/C4.bend"),
    ("V", HOME + "/bend3/PROOF/Val.bend"),
    ("N", HOME + "/cobol-bend3/bigint/nat.bend"),
    ("L", HOME + "/cobol-bend3/bigint/LAWS.bend"),
    ("BP", HOME + "/cobol-bend3/bigint/PROOF.bend"),
    ("D", HOME + "/cobol-bend3/cobol/data.bend"),
    ("AR", HOME + "/cobol-bend3/proof/ARRAY.bend"),
])
PATH2TAG = {p: t for t, p in MODS.items()}

HEAD = re.compile(r"^(@unsafe\s*$|def |law |type )")
NAME = re.compile(r"^(?:def|law|type)\s+([A-Za-z_][A-Za-z0-9_.]*)")
TOK = re.compile(r"[A-Za-z_][A-Za-z0-9_.]*")


def resolve(base, rel):
    import os
    return os.path.normpath(os.path.join(os.path.dirname(base), rel))


def parse(tag, path):
    """Blocks of a module: name -> (kind, text, order), plus its aliases."""
    lines = open(path).read().split("\n")
    aliases = {}
    blocks = []
    cur = None
    pending = []
    for ln in lines:
        m = re.match(r"^import\s+(\S+)\s+as\s+(\S+)", ln)
        if m:
            p = resolve(path, m.group(1)) if m.group(1).startswith(".") else m.group(1)
            aliases[m.group(2)] = PATH2TAG.get(p, p)
            continue
        if ln.startswith("import "):
            continue
        if HEAD.match(ln):
            if ln.startswith("@unsafe"):
                pending.append(ln)
                continue
            nm = NAME.match(ln).group(1)
            kind = ln.split()[0]
            cur = [kind, nm, pending + [ln]]
            pending = []
            blocks.append(cur)
        elif ln.startswith("#") or ln.strip() == "":
            if cur is not None and ln.strip() == "":
                cur = None
            pending.append(ln) if ln.startswith("#") else None
            if ln.strip() == "":
                pending = []
        else:
            if cur is not None:
                cur[2].append(ln)
    out = OrderedDict()
    for i, (kind, nm, text) in enumerate(blocks):
        key = (kind if kind != "law" else "law", nm)
        out[key] = (kind, "\n".join(text).rstrip() + "\n", i)
    return out, aliases


mods = {}
for tag, path in MODS.items():
    mods[tag] = parse(tag, path)

# defs (and laws, types) by (tag, name)
defs = {}
types = {}
for tag, (blocks, al) in mods.items():
    for (kind, nm), (k, text, i) in blocks.items():
        if kind == "type":
            types[(tag, nm)] = (text, i)
        elif kind == "law":
            defs.setdefault((tag, nm), {})["law"] = (text, i)
        else:
            if nm.startswith("Laws.") and mods[tag][1].get("Laws"):
                lt = mods[tag][1]["Laws"]
                defs.setdefault((lt, nm[5:]), {})["def"] = (text, i, tag)
            else:
                defs.setdefault((tag, nm), {})["def"] = (text, i, tag)

local_names = {}
for (tag, nm) in list(defs) + list(types):
    local_names.setdefault(tag, set()).add(nm)


def refs(tag, text, ctx_tag):
    """(tag, name) references in a block of module ctx_tag."""
    al = mods[ctx_tag][1]
    found = []
    for m in TOK.finditer(text):
        t = m.group(0)
        nxt = text[m.end(): m.end() + 1]
        head, _, rest = t.partition(".")
        if head in al and rest:
            tgt = al[head]
            if tgt in local_names and rest in local_names[tgt]:
                found.append((tgt, rest))
            continue
        if t in local_names.get(tag, ()) and (nxt == "(" or (tag, t) in types or t[0].isupper() or "." in t):
            found.append((tag, t))
    return found


def text_of(key):
    tag, nm = key
    parts = []
    if key in types:
        return [(types[key][0], tag)]
    d = defs[key]
    if "law" in d:
        parts.append((d["law"][0], tag))
    if "def" in d:
        parts.append((d["def"][0], d["def"][2]))
    return parts


def rename(text, own, ctx_tag, key_tag, own_name=None):
    al = mods[ctx_tag][1]

    def sub(m):
        t = m.group(0)
        nxt = m.string[m.end(): m.end() + 1]
        head, _, rest = t.partition(".")
        if head in al and rest:
            tgt = al[head]
            if tgt in local_names and rest in local_names[tgt]:
                return tgt + "." + rest
            return t
        if t in local_names.get(ctx_tag, ()) and (nxt == "(" or (ctx_tag, t) in types or t[0].isupper() or "." in t):
            return ctx_tag + "." + t
        return t
    out = TOK.sub(sub, text)
    # the header's own name: a law's proof `def Laws.x` becomes `def TAG.x`
    if own_name:
        out = re.sub(r"^(def|law)\s+[A-Za-z_][A-Za-z0-9_.]*", r"\1 " + own_name, out, count=1, flags=re.M)
    return out


# reachability from the roots (AR names)
roots = [tuple(r.split(":", 1)) if ":" in r else ("AR", r) for r in sys.argv[1:]]
seen = OrderedDict()
stack = list(roots)
while stack:
    k = stack.pop()
    if k in seen:
        continue
    if k not in defs and k not in types:
        sys.stderr.write("missing %s\n" % (k,))
        continue
    seen[k] = True
    for text, ctx in text_of(k):
        for r in refs(ctx if ctx != k[0] else k[0], text, ctx):
            if r not in seen:
                stack.append(r)
        # a law's proof in another module refers through that module's names
        if ctx != k[0]:
            for r in refs(ctx, text, ctx):
                if r not in seen:
                    stack.append(r)

order = list(MODS)


def pos(k):
    tag, nm = k
    if k in types:
        return (order.index(tag), types[k][1])
    d = defs[k]
    i = d["law"][1] if "law" in d else d["def"][1]
    return (order.index(tag), i)


# topological order, ties by module then position
deps = {}
for k in seen:
    ds = set()
    for text, ctx in text_of(k):
        for r in refs(ctx, text, ctx):
            if r in seen and r != k:
                ds.add(r)
    deps[k] = ds
emitted = []
done = set()
pending = sorted(seen, key=pos)
while pending:
    for k in pending:
        if deps[k] <= done:
            break
    else:
        k = pending[0]
        sys.stderr.write("cycle at %s\n" % (k,))
    pending.remove(k)
    done.add(k)
    emitted.append(k)

sys.stderr.write("%d definitions from: %s\n" % (len(emitted), ", ".join(
    "%s %d" % (t, sum(1 for k in emitted if k[0] == t)) for t in order if any(k[0] == t for k in emitted))))
print("# Arrays against a Nat-indexed model, and the U32 arithmetic under them.")
print("# Tree-shaken from cobol-bend3's proofs (proof/ARRAY.bend and what it")
print("# imports from bend3/PROOF and cobol-bend3/bigint) by proof/shake.py;")
print("# each definition is renamed after its module (C1, C4, V, BP, D, AR, ...).")
print("import Base\n")
# bend2's Word.adc goes through Word.adc.con on Bool.full_add's pair, which
# only reduces once full_add's first argument (the head bit of a) is known;
# bend3's took Pair.fst/snd. Proofs that unfold adc on a symbolic head bit
# are replaced here.
OVERRIDES = {
    ("V", "Adc.not"): """# subtracting b is adding not(b) with the same carry in
def V.Adc.not(n: Nat, a: Word(n), b: Word(n), +c: Bool) -> {Word.adc(n, a, b, True{}, c) == Word.adc(n, a, Word.not(n, b), False{}, c) : Word(n)}:
  match n a b:
    case 0n a b:
      {==}
    case 1n+(+p) WCon{False{}, +s} WCon{+y, +t}:
      +k = Bool.and(Bool.not(y), c)
      Equal.cong(Word(p), Word(1n+p), w => WCon{Bool.xor(Bool.not(y), c), w}, Word.adc(p, s, t, True{}, k), Word.adc(p, s, Word.not(p, t), False{}, k), V.Adc.not(p, s, t, k))
    case 1n+(+p) WCon{True{}, +s} WCon{+y, +t}:
      +k = Bool.or(Bool.not(y), c)
      Equal.cong(Word(p), Word(1n+p), w => WCon{Bool.not(Bool.xor(Bool.not(y), c)), w}, Word.adc(p, s, t, True{}, k), Word.adc(p, s, Word.not(p, t), False{}, k), V.Adc.not(p, s, t, k))
""",
}

# constructors are global names in bend2: the mirror tree's get their own
CTORS = [("D.TL{", "BTL{"), ("D.TN{", "BTN{"), ("  TL{x: U32}", "  BTL{x: U32}"), ("  TN{l: D.BT, r: D.BT}", "  BTN{l: D.BT, r: D.BT}")]
for k in emitted:
    tag, nm = k
    if k in OVERRIDES:
        print(OVERRIDES[k])
        continue
    for text, ctx in text_of(k):
        t = rename(text, k, ctx, tag, own_name=(tag + "." + nm))
        for a, b in CTORS:
            t = t.replace(a, b)
        t = re.sub(r"(?<![A-Za-z0-9_.])T([LN])\{", r"BT\1{", t)
        print(t)
