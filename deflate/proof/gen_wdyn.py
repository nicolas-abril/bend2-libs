#!/usr/bin/env python3
"""Generates proof/wdyn.bend: the windowed inflater's dynamic-header slice
(window.bend's sl_head .. wh_run .. wd_hlit .. wd_dist, which stops at the
tables) against stream.bend's BD, from gen_hdyn.py's DB.eq chain: the same
lets and steps with inflate's dyn_* mapped to window.bend's wd_*.

    python3 proof/gen_wdyn.py > proof/wdyn.bend
"""

import os
import re

HERE = os.path.dirname(os.path.abspath(__file__))
src = open(os.path.join(HERE, "gen_hdyn.py")).read()
src = src[:src.rindex("\ngen_db()")]
hook = '    import os\n    if os.environ.get("DBK"):'
assert hook in src
src = src.replace(hook, "    CAP.update(L=L, terms=terms, proofs=proofs, HS9R=HS9R, hb9=hb9, hb5=hb5)\n    return\n" + hook)
ns = {"CAP": {}, "__name__": "gen_hdyn"}
exec(compile(src, "gen_hdyn.py", "exec"), ns)
# the header only: the view is the header's bits, then rest (at least 128
# bits); the block's symbols are no piece of it
PS = ns["PS"]
PS6 = PS[:6]
PS[6] = "[]"
ns["Rk"] = [ns["flat"](PS[k:], "rest") for k in range(8)]
HV = "S.app(St.encb(fin, o, St.BD{nl, nd, nc, cl, rle, lit, dst, ts}), rest)"
assert HV in ns["DBP"]
ns["DBP"] = ns["DBP"].replace(HV, ns["flat"](PS6, "rest"))
ns["gen_db"]()
C = ns["CAP"]
cong, chain, eqT, lam, pruned = ns["cong"], ns["chain"], ns["eqT"], ns["lam"], ns["pruned"]
OUTA, r1, r6, T9, T5, NL, ND, DBP = (ns[k] for k in ["OUTA", "r1", "r6", "T9", "T5", "NL", "ND", "DBP"])
L, terms, proofs = C["L"], C["terms"], C["proofs"]
LB = "List<&2, Bool>"
Rk = ns["Rk"]
HV0 = "  +hv0 = " + chain(LB, ["Hb.rview(rs, E, r)", Rk[0], "S.app(S.bitsn(3n, hdx(fin)), %s)" % Rk[1]], [
    "hv", cong(LB, LB, lam("S.app(z, %s)" % Rk[1]), PS[0], "S.bitsn(3n, hdx(fin))", ns["sym"](LB, "S.bitsn(3n, hdx(fin))", PS[0], "hdx.bits(fin)"))])
L = [HV0 if x.startswith("  +hv0 = ") else x for x in L]


def tr(s):
    return s.replace("D.dyn_", "W.wd_").replace(", cap, at, fin)", ", at, fin)").replace(", D.Inf, ", ", W.Wz, ")


BR1 = "Hb.BR(d, rs, n, %s)" % r1
BR6 = "Hb.BR(d, rs, n, %s)" % r6
HF9 = "Hb.RHF(%s, lit, %s, False{})" % (T9, NL)
END = lambda a9, a5: "W.Wz{%s, %s, at, W.PHuf{D.Hs{%s, %s}}, fin}" % (BR6, OUTA, a9, a5)
HF5 = "Hb.RHF(%s, dst, %s, True{})" % (T5, ND)
wterms = [
    "W.sl_head(True{}, Hb.BR(d, rs, n, r), %s, at)" % OUTA,
    "W.wh_head(D.br_bits(3n, Hb.BR(d, rs, n, r)), %s, at)" % OUTA,
    "W.wh_head((%s, hdx(fin)), %s, at)" % (BR1, OUTA),
    "W.wh_run(U32.is_eq(U32.shrn(hdx(fin), 1n), 0), U32.is_eq(U32.shrn(hdx(fin), 1n), 1), %s, %s, at, U32.is_eq(U32.and(hdx(fin), 1), 1))" % (BR1, OUTA),
] + [tr(t) for t in terms[5:21]] + [END(C["hb9"], C["hb5"]), END(HF9, C["hb5"]), END(HF9, HF5)]
assert wterms[-1] == "W.Wz{%s, %s, at, W.PHuf{%s}, fin}" % (BR6, OUTA, C["HS9R"])
wproofs = [
    "{==}",
    cong("D.Br & U32", "W.Wz", lam("W.wh_head(z, %s, at)" % OUTA), "D.br_bits(3n, Hb.BR(d, rs, n, r))", "(%s, hdx(fin))" % BR1, "bte0"),
    "{==}",
    "run.wdy(fin, %s, %s, at)" % (BR1, OUTA),
] + [tr(p) for p in proofs[5:20]] + [
    "{==}",
    cong("D.Huf", "W.Wz", lam(END("z", C["hb5"])), C["hb9"], HF9, "hbL"),
    cong("D.Huf", "W.Wz", lam(END(HF9, "z")), C["hb5"], HF5, "hbD"),
]
assert wterms[4] == "W.wd_hlit(D.br_bits(5n, %s), %s, at, fin)" % (BR1, OUTA), wterms[4]
# the checks (window.bend's wh_type, wd_nlit) pass: BTYPE 10 is no 11,
# HLIT at most 29 (nl < 287: stream.bend's bx)
assert wterms[2] == "W.wh_head((%s, hdx(fin)), %s, at)" % (BR1, OUTA) and wproofs[2] == "{==}"
WT = "W.wh_type(%%s, %s, %s, at, hdx(fin))" % (BR1, OUTA)
wterms[3:3] = [WT % "True{}"]
wproofs[2:3] = [cong("Bool", "W.Wz", lam(WT % "z"), "U32.is_lt(hdx(fin), 6)", "True{}", "hty.dy(fin)"), "{==}"]
k = [i for i, t in enumerate(wterms) if t.startswith("W.wd_hlit((")]
assert len(k) == 1 and wterms[k[0] + 1].startswith("W.wd_hdist(") and wproofs[k[0]] == "{==}", (k, wproofs[k[0]])
k = k[0]
HL = wterms[k]
pre = "W.wd_hlit(("
suf = "), %s, at, fin)" % OUTA
assert HL.endswith(suf)
inner = HL[len(pre):-len(suf)]
VV = "U32.from_nat(Nat.sub(nl, 257n))"
assert inner.endswith(", " + VV), inner[-80:]
BR2 = inner[:-len(", " + VV)]
WN = "W.wd_nlit(%%s, %s, %s, %s, at, fin)" % (BR2, VV, OUTA)
wterms[k + 1:k + 1] = [WN % "True{}"]
wproofs[k:k + 1] = [cong("Bool", "W.Wz", lam(WN % "z"), "U32.is_lt(%s, 30)" % VV, "True{}", "hl30(nl, h287)"), "{==}"]
# WDK=k (bisecting): the chain cut at term k, as gen_hdyn's DBK=k
NAME = "WDH"
if os.environ.get("WDK"):
    k = int(os.environ["WDK"])
    wterms, wproofs, NAME = wterms[:k + 1], wproofs[:k], "WDT"
body = chain("W.Wz", wterms, wproofs)
concl = eqT(wterms[0], wterms[-1], "W.Wz")


# the parameters the rest needs
def split_params(p):
    res, depth, cur = [], 0, ""
    for ch in p:
        if ch in "({<":
            depth += 1
        elif ch in ")}>":
            depth -= 1
        if ch == "," and depth == 0:
            res.append(cur.strip())
            cur = ""
        else:
            cur += ch
    res.append(cur.strip())
    return res


params = split_params(DBP) + ["+h287: {Nat.is_lt(nl, 287n) == True{} : Bool}"]
pname = lambda p: p.split(":", 1)[0].strip().lstrip("+-")
# hdyn's names, qualified
hd = open(os.path.join(HERE, "hdyn.bend")).read()
defs = sorted(set(re.findall(r"^def ([A-Za-z0-9_.]+)\(", hd, re.M)), key=len, reverse=True)
types = set(re.findall(r"^type ([A-Za-z0-9_]+)", hd, re.M)) | set(re.findall(r"^  ([A-Z][A-Za-z0-9_]*)\{", hd, re.M))


def gen(NAME, concl, body):
    lets = pruned(L, body)
    need = set(re.findall(r"[A-Za-z0-9_.]+", concl + lets + body))
    keep = [False] * len(params)
    for i in range(len(params) - 1, -1, -1):
        if pname(params[i]) in need:
            keep[i] = True
            need |= set(re.findall(r"[A-Za-z0-9_.]+", params[i].split(":", 1)[1]))
    P = ", ".join(p for p, k in zip(params, keep) if k)
    text = "def %s(%s) -> %s:\n%s\n  %s\n" % (NAME, P, concl, lets, body)
    local = set(pname(p) for p, k in zip(params, keep) if k) | set(l.split("=", 1)[0].strip().lstrip("+") for l in lets.split("\n") if l.strip())
    for nm in defs:
        if nm in local:
            continue
        text = re.sub(r"(?<![A-Za-z0-9_.])%s(?=\()" % re.escape(nm), "Hd." + nm, text)
    for nm in sorted(types, key=len, reverse=True):
        text = re.sub(r"(?<![A-Za-z0-9_.])%s(?![A-Za-z0-9_.(])" % re.escape(nm), "Hd." + nm, text)
        text = re.sub(r"(?<![A-Za-z0-9_.])%s(?=\{)" % re.escape(nm), "Hd." + nm, text)
    return text


text = gen(NAME, concl, body)
# the reader after the header, and the tables (for the slices after it)
EXTRA = [
    ("WDH.i", "{Hb.rinv(%s) == True{} : Bool}" % r6, "rli"),
    ("WDH.v", "{Hb.rview(rs, E, %s) == rest : %s}" % (r6, LB), "rlv"),
    ("WDH.tl", "{Hb.tbv(9n, %s, lit, %s, Q) == True{} : Bool}" % (T9, NL), "htL"),
    ("WDH.td", "{Hb.tbv(5n, %s, dst, %s, Q) == True{} : Bool}" % (T5, ND), "htD"),
]
# the header's size: ncl < 20, at most 321 run-length tokens
F2 = "U32.to_nat((%s + 1 : U32))" % ns["TOT"]
LA = "lenA(ann(rle))"
EXTRA += [
    ("WDH.c", "{Nat.is_lt(nc, 20n) == True{} : Bool}", "w6"),
    ("WDH.a8", "{all8(cl) == True{} : Bool}", "w8"),
    ("WDH.n", "{Nat.is_lt(%s, Nat.add(289n, 33n)) == True{} : Bool}" % LA,
     "Nt.le.lt(%s, Nat.add(nl, nd), Nat.add(289n, 33n), Equal.trans(Bool, Nat.is_lt(%s, 1n+Nat.add(nl, nd)), Nat.is_lt(%s, %s), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(%s, z), 1n+Nat.add(nl, nd), %s, Equal.sym(Nat, %s, 1n+Nat.add(nl, nd), eF)), hfA), hlt)"
     % (LA, LA, LA, F2, LA, F2, F2)),
]
extra = "" if os.environ.get("WDK") else "".join("\n" + gen(nm, c, b) for nm, c, b in EXTRA)

print("""# The windowed inflater's dynamic-Huffman header slice (window.bend's
# sl_head, wh_run, wd_hlit .. wd_dist: the header and the tables, not the
# symbols) against stream.bend's BD: hdyn's DB.eq up to the tables, with
# inflate's dyn_* replaced by window.bend's wd_*. Generated by
# proof/gen_wdyn.py from gen_hdyn.py.
import Base
import ./spec.bend as S
import ./stream.bend as St
import ./rbits.bend as RB
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./reader.bend as Rd
import ./hcnt.bend as K
import ./htab.bend as T
import ./hft.bend as Ft
import ./tables.bend as Tb
import ./header.bend as Hh
import ./hblock.bend as Hb
import ./hdyn.bend as Hd
import ../deflate.bend as D
import ../window.bend as W
import ../../proof-kit/nat.bend as Nt

# BTYPE 10 goes on to the dynamic header, with BFINAL as last
def run.wdy(+fin: Bool, -br: D.Br, -out: Array<U32>, +pos: U32) -> {W.wh_run(U32.is_eq(U32.shrn(Hd.hdx(fin), 1n), 0), U32.is_eq(U32.shrn(Hd.hdx(fin), 1n), 1), br, out, pos, U32.is_eq(U32.and(Hd.hdx(fin), 1), 1)) == W.wd_hlit(D.br_bits(5n, br), out, pos, fin) : W.Wz}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

# a dynamic block's header is no BTYPE 11
def hty.dy(+fin: Bool) -> {U32.is_lt(Hd.hdx(fin), 6) == True{} : Bool}:
  match fin:
    case True{}:
      {==}
    case False{}:
      {==}

# HLIT (nl - 257) is at most 29 when nl < 287
def hl30(+nl: Nat, +h: {Nat.is_lt(nl, 287n) == True{} : Bool}) -> {U32.is_lt(U32.from_nat(Nat.sub(nl, 257n)), 30) == True{} : Bool}:
  +k = Nat.sub(nl, 257n)
  +hk = Hd.subk.lt(257n, nl, 30n, {==}, h)
  +ek = Hd.fnk(k, Arr.BP.lt.trans(k, 30n, 40n, hk, {==}))
  Equal.trans(Bool, U32.is_lt(U32.from_nat(k), 30), Nat.is_lt(U32.to_nat(U32.from_nat(k)), 30n), True{}, Arr.AR.u32.lt(U32.from_nat(k), 30),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat(U32.from_nat(k)), 30n), Nat.is_lt(k, 30n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 30n), U32.to_nat(U32.from_nat(k)), k, ek), hk))

# Exported: a header slice over a well-formed dynamic-Huffman block's
# header (hdyn's dbw; the view is the header's bits, then rest) leaves the reader past the run-length tokens (r6, as
# DB.eq's) in the Huffman phase with the block's two tables""")
print(text + extra, end="")
