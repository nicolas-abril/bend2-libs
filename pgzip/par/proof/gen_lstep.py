# Writes lstep.bend: one slice of seg.bend from any snapshot, against the
# model (deflate/proof/wstep.bend's STEP on lanes). Runs the STEP part of
# gen_wstep.py with other texts for the output array and for the results.
# Run from its directory: python3 gen_lstep.py OUT
import io
import os
import re
import sys

DP = "../../../deflate/proof/"
sys.path.insert(0, DP)
sys.dont_write_bytecode = True
import xparam  # noqa: E402
import mbparam  # noqa: E402

GW = open(DP + "gen_wstep.py").read()
LH = open("lhuf.bend").read()
WT = open(DP + "wstep.bend").read()


def sub(t, a, b, n=1):
    assert t.count(a) >= 1 and (n is None or t.count(a) == n), (a, t.count(a))
    return t.replace(a, b)


LB = "Nat.double(Arr.AR.P2(e))"
OK = lambda t, os: "{Bool.and(Arr.AR.perf(e, %s), R.rep(Tw, e, %s, %s)) == True{} : Bool}" % (t, t, os)
head = GW[:GW.index("out = []\nw = out.append")]
step = GW[GW.index("# ---------------------------------------------------------------- STEP.U"):GW.index("# The run\n# -------")]
step = step.rstrip() + '\n""")\n'
head = sub(head, 'return f"Arr.AR.toArr(Pk.packr(e, {os}))"', 'return "Arr.AR.toArr(Ga)"')
head = sub(head, 'f"W.slice(sph({s})', 'f"lslice(sph({s})')
head = sub(head, 'x => SR({SLHS(os, pos, s)}, {TY}, {os}, {s}, x)>"', 'x => LSR({SLHS(os, pos, s)}, {TYL}, {os}, {s}, x)>"')
head = sub(head, 'TY = "', 'TYL = "z, I, N, n, d, eof, e, Tw, Q, T, F, G, lim"\nTY = "')
head = sub(head, 'Nat.add(U32.to_nat(lim), 15n), Lk.Bd(e))', 'Nat.add(U32.to_nat(lim), 15n), %s)' % LB)
head = sub(head, '("dF1", "Nat"), (', '("Tw", "Arr.D.BT"), ("hTw", "{Ll.ids(Tw, 256n) == True{} : Bool}"), ("dF1", "Nat"), (')


def whuf_ret(n):
    """the result type of lhuf.bend's lemma n, its own defs qualified"""
    i = LH.index("\ndef %s(" % n) + 5 + len(n)
    d, k = 0, i
    while True:
        d += (LH[k] in "([{") - (LH[k] in ")]}")
        if d == 0:
            break
        k += 1
    t = LH[LH.index("->", k) + 2:LH.index(":\n  ", k)]
    # xparam and mbparam put xb and mfl back
    t = re.sub(r"(?<![\w.])(Wh\.GI|GI)\(mfl, xb, ", r"\1(", t)
    return re.sub(r"(?<![\w.])(LZ|STR)\(", r"Lh.\1(", " ".join(x.strip() for x in t.split("\n")).strip().replace("W.slice(fast, ", "W.slice(False{}, "))


# the array and its tree go with the window's bytes
step = step.replace("+os: List<&2, U32>, +pos: U32, ", "+os: List<&2, U32>, +pos: U32, +Ga: Arr.D.BT, +hGa: " + OK("Ga", "os").replace("{", "{{").replace("}", "}}") + ", +hB: {{Nat.is_lt(Pk.lenn(os), Q) == False{{}} : Bool}}, ")
step = step.replace("{CA}, os, pos, ", "{CA}, os, pos, Ga, hGa, hB, ")
# after wstep's own HSKO/HSDO (the .ob lemmas' arguments, GI's hw split)
HK = 'HSKA = HSKA.replace("HW", HWL(MUv)).replace("HM", HWR(MUv))\n'
step = sub(step, HK, HK + "HSKO = HSKO.replace('hlim', BH)\nHSKA += ', Tw, hTw, Ga, hGa, hB'\n")
HK = 'HSDA = HSDA.replace("HW", HWL(MSb0)).replace("HM", HWR(MSb0))\n'
step = sub(step, HK, HK + "HSDO = HSDO.replace('hlim', BH)\nHSDA += ', Tw, hTw, Ga, hGa, hB'\n")
for n, o in [("HSK", "HSKO"), ("HSE", "HSKO"), ("HSD", "HSDO")]:
    step = step.replace("Wh.%s.ob({%sA})" % (n, o[:3]), "Wh.%s.ob({%s})" % (n, o)).replace("Wh.%s({" % n, "Lh.%s({" % n)
step = sub(step, 'HDA = "z, I, N, n, d, eof, e, lim', 'HDA = "z, I, N, n, d, eof, Ga, lim')
# the lanes' Huffman slices (lhuf) run the unchecked steps: no tsx
for n in ["HSK", "HSE"]:
    step = sub(step, "Lh.%s({HSKA}, hx)" % n, "Lh.%s({HSKA})" % n)
for n in ["HFX", "HST", "HDY"]:
    step = sub(step, "Wh.%s(" % n, "Lh.%s(" % n)
step = step.replace("W.wc_run(", "P.wc_run(").replace("W.ws_run(", "P.ws_run(")
# results that keep the array: the equation with its tree
out = []
i = 0
for m in re.finditer(r"\(Rr\{\{os, pos, .*?\}\}\}\},\s*\(", step, re.S):
    assert m.start() >= i
    k, d = m.end(), 0
    while not (step[k] == "," and d == 0):
        d += (step[k] in "([{") - (step[k] in ")]}")
        k += 1
    out.append(step[i:m.end()] + "(Ga, (" + step[m.end():k] + ", hGa))")
    i = k
step = "".join(out) + step[i:]
# a stored slice's outcome
EQ = re.compile(r'\+eq: \{\{\{SLHS\("os", "pos", SSv\)\} == W\.wh_go\(.*? : W\.Wz\}\},')
assert len(EQ.findall(step)) == 2
PO = 'So.posc(U32.to_nat(U32.and({SM}, 3)), So.posw(U32.to_nat(U32.shrn({SM}, 2n)), p))'
STA = 'd, {WIN}, ' + PO + ', n, e, Tw, {POS2}, {L2}, fin, {OS2}'
step = EQ.sub(lambda m: '+eq: Lh.STR({SLHS("os", "pos", SSv)}, ' + STA + '),', step)
for v, n in [("True", "T"), ("False", "F")]:
    r = re.compile(r'\(Equal\.trans\(W\.Wz, \{SLHS\("os", "pos", SSv\)\}, W\.wh_go\(U32\.is_eq\(\{L2\}, 0\), [^\n]*? W\.wh_go\(%s\{\{\}\}, [^\n]*\n[^\n]*, ec\)\),\n' % v)
    assert len(r.findall(step)) == 1, v
    step = r.sub(lambda m: '(STR.%s({SLHS("os", "pos", SSv)}, %s, Nat.add(P, {M}), ec, eq),\n' % (n, STA), step)

g = {"__name__": "gen", "BH": "Ll.BW(e, Nat.add(U32.to_nat(lim), 15n), hlim)", "re": re}
exec(head + "out = []\nw = out.append\n" + GW[GW.index("PATS = {"):GW.index("def sfun(")], g)
g["whuf_ret"] = whuf_ret
exec(step, g)
body = "".join(g["out"])
src = GW[GW.index("def callee_first"):GW.index("# the loop the slices run")]
exec(src, g)
body = g["callee_first"](body)

# wstep's own names
for n in sorted(set(re.findall(r"(?m)^def ([\w.]+)\(", WT)), key=len, reverse=True):
    if not n.startswith("STEP") and n not in ("SR", "RQ", "WC1", "WC2", "R"):
        body = re.sub(r"(?<![\w.])(?<!def )%s\(" % re.escape(n), "Wt.%s(" % n, body)
body = re.sub(r"(?<![\w.])(SH|SU|SS|SE|KL|KF|KI|Rr)\{", r"Wt.\1{", body)
body = re.sub(r"(?<![\w.])(Rr|Sp|Sk)(?=[, )])", r"Wt.\1", body)

LHS = "lhs: W.Wz, +z: List<&2, U32>, +I: Nat, +N: Nat, +n: U32, +d: Nat, +eof: Bool, +e: Nat, +Tw: Arr.D.BT, +Q: Nat, +T: List<&2, Bool>, +F: List<&2, U32>, +G: List<&2, U32>, +lim: U32, +os: List<&2, U32>"
imp = "".join(re.sub(r"^import (\.\./\.\./|\.\./|\./)", lambda m: "import " + {"./": DP, "../": "../../../deflate/", "../../": "../../../"}[m[1]], l) + "\n"
              for l in re.findall(r"(?m)^import \..*$", WT))
imp += "import ../seg.bend as P\nimport ./lrep.bend as R\nimport ./lloop.bend as Ll\nimport ./lhuf.bend as Lh\nimport " + DP + "wstep.bend as Wt\n"
STRA = "-w: W.Wz, +d: Nat, +rs: List<&2, U32>, +ip: U32, +n: U32, +e: Nat, +Tw: Arr.D.BT, +at: U32, +left: U32, +last: Bool, +os: List<&2, U32>, +P: Nat"


def strx(n, c, ph):
    go = lambda c: "W.wh_go(%s, D.Br{Arr.AR.toArr(Pk.packr(d, rs)), ip, n, 0, 0}, Arr.AR.toArr(t), at, left, last)" % c
    return f"""
def STR.{n}({STRA}, +ec: {{U32.is_eq(left, 0) == {c} : Bool}}, h: Lh.STR(w, d, rs, ip, n, e, Tw, at, left, last, os)) -> Lh.LZ(w, d, rs, n, e, Tw, Hb.RS{{ip, 0, 0, P, 0n}}, os, at, {ph}, last):
  match h:
    case (+t, +h1):
      match h1:
        case (+q, +hG):
          (t, (Equal.trans(W.Wz, w, {go("U32.is_eq(left, 0)")}, {go(c)}, q, Equal.cong(Bool, W.Wz, x => {go("x")}, U32.is_eq(left, 0), {c}, ec)), hG))
"""


WCP = "+k: U32, -br: D.Br, -out: Array<U32>, +pos: U32, -hs: D.Hs, +last: Bool"
pre = f"""# One slice of the lanes decoder (seg.bend) from any snapshot, against the
# model: deflate/proof/wstep.bend's STEP (its snapshots, its invariant INV,
# its measure) with a lane array standing for the window's bytes
# (lhuf.bend's LZ). Written by gen_lstep.py.
import Base
{imp}
# a slice in any phase
def lslice(ph: W.Ph, r: D.Br & U32, out: Array<U32>, +pos: U32, last: Bool, +lim: U32, +eof: Bool) -> W.Wz:
  match ph:
    case W.PHead{{}}:
      W.slice(False{{}}, W.PHead{{}}, r, out, pos, last, lim, eof)
    case W.PHuf{{hs}}:
      P.sl_huf(r, out, pos, hs, last, lim)
    case W.PSto{{left}}:
      P.sl_sto(r, out, pos, left, last, lim, eof)
    case W.PEnd{{}}:
      W.slice(False{{}}, W.PEnd{{}}, r, out, pos, last, lim, eof)
    case W.PFull{{p}}:
      W.slice(False{{}}, W.PFull{{p}}, r, out, pos, last, lim, eof)
    case W.PIn{{p}}:
      W.slice(False{{}}, W.PIn{{p}}, r, out, pos, last, lim, eof)

# Exported: a state lhs is snapshot s's, left by k, on lanes for os
def LQ(-lhs: W.Wz, +d: Nat, +rs: List<&2, U32>, +n: U32, +e: Nat, +Tw: Arr.D.BT, +os: List<&2, U32>, +pos: U32, +s: Wt.Sp, +k: Wt.Sk) -> Data:
  Lh.LZ(lhs, d, rs, n, e, Tw, Wt.srd(s), os, pos, Wt.wrap(k, Wt.sph(s)), Wt.slast(s))

# Exported: a slice's outcome from snapshot s
def LSR({LHS}, +s: Wt.Sp, +x: Wt.Rr) -> Data:
  match x:
    case Wt.Rr{{+os2, +pos2, +s2, +k}}:
      Sigma<&2, &2, LQ(lhs, d, Wp.win(z, I, N), n, e, Tw, os2, pos2, s2, k), _ =>
      Sigma<&2, &2, Wt.INV(xb, z, I, N, eof, T, Q, F, G, os2, pos2, s2), _ =>
      Sigma<&2, &2, {{Wt.prog(k, s2, S.blen(Wm.menc(Wt.smod(s2))), S.blen(Wm.menc(Wt.smod(s)))) == True{{}} : Bool}}, _ =>
      Sigma<&2, &2, Wt.OW(os2, pos2, k, eof, lim, N, Hb.rP(Wt.srd(s2))), _ => Wt.SFX(os2, os)>>>>
{strx("T", "True{}", "W.PHead{}")}{strx("F", "False{}", "W.PSto{left}")}
def WC1(+x: Bool, +c: Bool, +e: {{x == c : Bool}}, +y: Bool, {WCP}) -> {{P.wc_run(x, y, k, br, out, pos, hs, last) == P.wc_run(c, y, k, br, out, pos, hs, last) : W.Wz}}:
  Equal.cong(Bool, W.Wz, z => P.wc_run(z, y, k, br, out, pos, hs, last), x, c, e)

def WC2(+x0: Bool, +x: Bool, +c: Bool, +e: {{x == c : Bool}}, {WCP}) -> {{P.wc_run(x0, x, k, br, out, pos, hs, last) == P.wc_run(x0, c, k, br, out, pos, hs, last) : W.Wz}}:
  Equal.cong(Bool, W.Wz, z => P.wc_run(x0, z, k, br, out, pos, hs, last), x, c, e)

"""
text = pre + body


# the view's extra bytes xb: xparam's pass, with this file's imports
def needs(t):
    xs, hs = set(), set()
    for m in xparam.DEF.finditer(t):
        line = t[m.start():t.index("\n", m.start())].replace("(+mfl: U32, ", "(", 1)
        if line.startswith("def %s(+xb: Nat" % m[1]) or line.startswith("def %s(+fast: Bool, +xb: Nat" % m[1]):
            xs.add(m[1])
            if "+hxb:" in line:
                hs.add(m[1])
    return xs, hs


xparam.imports = lambda t: {"Wt": needs(WT), "Lh": needs(LH), **{a: needs(open(DP + f).read()) for f, a in [("wrun.bend", "Wr"), ("whuf.bend", "Wh"), ("weof.bend", "We"), ("wvb.bend", "Wv")]}}
text = xparam.generic(text)
text = re.sub(r"Lh\.(HFX|HST|HDY)\(xb, ", r"Lh.\1(xb, False{}, ", text)
text = re.sub(r"Wh\.HPE\(", "Wh.HPE(False{}, ", text)
# the member's floor mfl: mbparam's pass (lslice's slices take it)
# (imports resolve from this directory, wherever OUT is)
HERE = os.path.join(os.path.dirname(os.path.abspath(__file__)), "lstep.bend")
text = mbparam.generic(mbparam.prog(text, HERE), HERE)
open(sys.argv[1], "w").write(text)
