# Generates proof/hb5.bend: the output bound from the chunks' room budgets
# at writer depth dm (HB.gt0Y at dm = 18): per chunk, BKY (hbk) on the run
# DFQI (dfw3) gives the final writer af with d8 hn(af) <= W(F0, N - B0) <=
# d8(Hc), Hc = 317520, so the chunk's Sink holds < Hc + 11 bytes (LKAY,
# hb2's LKA with hn(af) <= Hc for hn.le); hb3 / hb4's sums with that bound.
# `python3 proof/gen_hb5.py proof/hb5.bend`
import sys, re, os, tempfile
here = os.path.dirname(os.path.abspath(__file__))
ns = {}
tmp = tempfile.mkdtemp()
argv0 = sys.argv
# gen_dfw4 reads the untransformed dfx.bend (before gen_zt): regenerate it
import subprocess
subprocess.run([sys.executable, os.path.join(here, "gen_dfx.py"), os.path.join(here, "entile7.bend"), os.path.join(tmp, "dfx.bend")], check=True)
sys.argv = ["gen_dfw4.py", os.path.join(tmp, "dfx.bend"), os.path.join(tmp, "w4.bend")]
exec(open(os.path.join(here, "gen_dfw4.py")).read(), ns)
sys.argv = argv0
V, run, HYV, STV, hz, hdn, hm, hL, P, PA, HS = [ns[k] for k in "V run HYV STV hz hdn hm hL P PA HS".split()]
def fix(x): return x.replace("Lp.", "P.")
hb2 = open(os.path.join(here, "hb2.bend")).read()
hb3 = open(os.path.join(here, "hb3.bend")).read()
hb4 = open(os.path.join(here, "hb4.bend")).read()
def getdef(src, nm):
    i = src.index(f"def {nm}(")
    m = re.search(r"\n\n", src[i:])
    return src[i:i + m.start()] if m else src[i:]
Hc = "U32.to_nat(317520)"
X = "U32.to_nat(253952)"
# LKAY
lka = getdef(hb2, "LKA").replace("def LKA(", "def LKAY(")
lka = lka.replace("+hw: {Wr.wi(16n, af, dm) == True{} : Bool})\n", "+hw: {Wr.wi(16n, af, dm) == True{} : Bool}, +Hc: Nat, +hH: {Nat.is_lt(Sk.hn(Wr.aw.h(af)), 1n+Hc) == True{} : Bool})\n", 1)
assert "+Hc: Nat" in lka
lka = lka.replace("[])), Nat.add(Lk.Bd(dm), 11n)) == True{} : Bool}:", "[])), Nat.add(Hc, 11n)) == True{} : Bool}:", 1)
lka = lka.replace("Nat.add(H, 11n), Nat.add(Lk.Bd(dm), 11n), H1b.d8.lt(", "Nat.add(H, 11n), Nat.add(Hc, 11n), H1b.d8.lt(")
lka = lka.replace("Nt.add.le.l(H, Lk.Bd(dm), 11n, E3.hn.le(16n, af, dm, hw))", "Nt.add.le.l(H, Hc, 11n, hH)")
assert "hn.le" not in lka and "Lk.Bd(dm), 11n" not in lka
lkac = lka[lka.index("    -> {")+len("    -> "):lka.index("}:\n")+1]
# chunk k's lets from LKK
lkk = getdef(hb2, "LKK")
lets = [l for l in lkk.split("\n") if l.startswith("  +h = ") or l.startswith("  +hM = ") or l.startswith("  +hend = ")]
# LKK's LK2 call (under C.RK.lt, one more closing paren)
lkkcall = [l for l in lkk.split("\n") if l.startswith("    LK2(")][0]
args = lkkcall[len("    LK2("):-2]
def split(s):
    out, dep, cur = [], 0, ""
    for c in s:
        if c in "([{": dep += 1
        if c in ")]}": dep -= 1
        if c == "," and dep == 0: out.append(cur.strip()); cur = ""
        else: cur += c
    out.append(cur.strip()); return out
LA = split(args)
# LK2's params: t, d, h, hd, h2, start, n, dd, last, good, lazy, nice, ch, slow, hb, N, ku, Db, hN, hDb, hNb, hZ, heK, hD, Q, dm, hdm, hdm4, h36, hI, hM, hend, w
tk, dk, hk_, hdk, h2k, startk, nk, ddk, lastk, _, _, _, _, _, hbk = LA[:15]
LKR = getdef(hb2, "LKA")
def instl(t, m):
    return re.sub(r"(?<![\w.])([A-Za-z_]\w*)(?![\w(])", lambda mm: "(" + m[mm.group(1)] + ")" if mm.group(1) in m else mm.group(1), t)
concl = lkk[lkk.index("    -> {"):lkk.index("}:\n") + 1].replace("Nat.add(Lk.Bd(dm), 11n)", f"Nat.add({Hc}, 11n)")
lf = V['L'][len("U32.to_nat("):-1]
F0 = V['fuel']
Nn = f"U32.to_nat({nk})"; B0 = V['B']
Wst = f"Sz.W({F0}, Nat.sub({Nn}, {B0}))"
runlf = fix(run('')).replace(f", slow, {V['L']}, ", f", slow, {lf}, ", 1)
HH = "+hdm: {Nat.is_lt(dm, 16n) == False{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +hD: {Tb.chk(Tb.KD{}, U32.to_nat(32768), 1) == True{} : Bool}, +hQ: {Sp.p2(15n) == Q : Nat}, +hdm7: {Nat.is_lt(7n+dm, 32n) == True{} : Bool}"
HHA = "hdm, hdm30, hD, hQ, hdm7"
def splitp(x, angle=True):
    o, dep, cur = [], 0, ""
    for c in x:
        if c in "([{" or (angle and c == "<"): dep += 1
        if c in ")]}" or (angle and c == ">"): dep -= 1
        if c == "," and dep == 0: o.append(cur.strip()); cur = ""
        else: cur += c
    o.append(cur.strip()); return o
hbksrc = open(os.path.join(here, "hbk.bend")).read()
bi = hbksrc.index("def BKY("); bj = hbksrc.index("\n    -> ", bi); bsig = hbksrc[bi + len("def BKY("):bj]
bps = splitp(bsig[:bsig.rindex(")")])
bnames = [x.split(":")[0].strip("+ ") for x in bps]; btypes = [x.split(":", 1)[1].strip() for x in bps]
bargs = splitp(runlf, False) + splitp(fix(HYV), False) + splitp(fix(STV), False) + ["good", "Es.EDK(slow)", "hend", Wst, f"HY0({Wst})", "w"]
assert len(bargs) == len(bnames), (len(bargs), len(bnames))
bsub = dict(zip(bnames, bargs))
def inst(t):
    return re.sub(r"(?<![\w.])([A-Za-z_]\w*)(?![\w(])", lambda m: "(" + bsub[m.group(1)] + ")" if m.group(1) in bsub else m.group(1), t)
HENDT = inst(btypes[bnames.index("hend")])[1:-1] if False else inst(btypes[bnames.index("hend")])
DFQT = inst(btypes[bnames.index("w")])
BRYt = f"Hk.BRY({F0}, False{{}}, slow, {lf}, 17n, Es.kE(slow), {tk}, {nk}, lazy, nice, ch, good, {lastk}, 16n, dm, {fix(V['z'])}, Wr.AW{{[], 65536, 0, 0, 0}}, {Wst})"
out = []
imp = """import Base
import ./spec.bend as Sp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./lzl.bend as Z
import ./topa.bend as Ta
import ./tables.bend as Tb
import ../../proof-kit/divmod.bend as DM
import ./enbk.bend as Eb
import ./enloop.bend as El
import ./enchk.bend as Ek
import ./enstart.bend as Es
import ./enfuel2.bend as Fu2
import ./entile.bend as Et
import ./entile3.bend as E3
import ./entile4.bend as E4
import ./entile6.bend as E6
import ./entile7.bend as E7
import ./entile8.bend as E8
import ./entile11.bend as E11
import ./chunks.bend as C
import ./chunks2.bend as C2
import ./lz77.bend as Lz
import ./l0loop.bend as L0l
import ./hb1.bend as H1b
import ./hb3.bend as H3b
import ./dfi2.bend as I2
import ./dfi4.bend as Df4
import ./dfx.bend as Dx
import ./dfw1.bend as W1
import ./dfw3.bend as W3
import ./dfw4.bend as W4
import ./sharp0.bend as Sz
import ./bignx.bend as Bx
import ./hbk.bend as Hk
import ./room18.bend as R18
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt
"""
out.append("""# Output bound, part 6 (PROOF-PLAN.md, "Room at 18"): hb at writer depth
# dm from the chunks' room budgets HRX (no PCKX): per chunk, BKY (hbk.bend)
# on the run DFQI gives the final writer af with d8 hn(af) <= W(F0, N - B0)
# <= 640 + 10 * 253952 = d8(317520), so the chunk's Sink holds fewer than
# Hc + 11 bytes, Hc = 317520 (LKAY: hb2's LKA with hn(af) <= Hc for
# hn.le); then hb3's sum (ALBY, HBTY) and hb4's top (HB.gt0Y at dm = 18).
# Generated by `python3 proof/gen_hb5.py proof/hb5.bend`.
""" + imp)
out.append("# hb2's LKA with a bound Hc on the final writer's bytes\n" + lka + "\n")
out.append(f"""# 160 F <= 640 + y for the fuel F = y / 256 + 4
def F160M(q: Nat) -> {{Sz.F160(q) == Nat.mul(q, 160n) : Nat}}:
  match q:
    case 0n:
      {{==}}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.add(160n, z), Sz.F160(p), Nat.mul(p, 160n), F160M(p))

def FB2(+y: U32, +h: {{Nat.is_lt(Nat.add(U32.to_nat(y), 3n), Arr.AR.P2(19n)) == True{{}} : Bool}}) -> {{Nat.is_lt(Sz.F160(U32.to_nat((y / 256 + 4 : U32))), 1n+Nat.add(640n, U32.to_nat(y))) == True{{}} : Bool}}:
  +q = U32.to_nat((y / 256 : U32))
  +W = U32.to_nat(256)
  +lW = Nt.nlt.le(Nat.mul(q, W), U32.to_nat(y), L0l.jle(Nat.mul(q, W), U32.to_nat((y % 256 : U32)), U32.to_nat(y), R18.DV256(y)))
  +lq = Nt.le.trans(q, Nat.mul(q, W), U32.to_nat(y), Nt.le.rw(q, Nat.mul(q, 1n), Nat.mul(q, W), Equal.sym(Nat, Nat.mul(q, 1n), q, Equal.trans(Nat, Nat.mul(q, 1n), Nat.mul(1n, q), q, Sz.MC(q, 1n), Arr.C4.Nat.add_zero(q))), Sz.MMG(q, 1n, W, {{==}})), lW)
  +e4 = Es.add4(19n, {{==}}, (y / 256 : U32), q, {{==}}, Nt.le.lt(Nat.add(q, 3n), Nat.add(U32.to_nat(y), 3n), Arr.AR.P2(19n), Nt.add.le.l(q, U32.to_nat(y), 3n, lq), h))
  +l160 = Nt.le.rw(Sz.F160(q), Nat.mul(q, 160n), U32.to_nat(y), F160M(q), Nt.le.trans(Nat.mul(q, 160n), Nat.mul(q, W), U32.to_nat(y), Sz.MMG(q, 160n, W, {{==}}), lW))
  Nt.le.rw(Sz.F160(U32.to_nat((y / 256 + 4 : U32))), Sz.F160(Nat.add(4n, q)), Nat.add(640n, U32.to_nat(y)), Equal.trans(Nat, Sz.F160(U32.to_nat((y / 256 + 4 : U32))), Sz.F160(Nat.add(q, 4n)), Sz.F160(Nat.add(4n, q)), Equal.cong(Nat, Nat, z => Sz.F160(z), U32.to_nat((y / 256 + 4 : U32)), Nat.add(q, 4n), e4), Equal.cong(Nat, Nat, z => Sz.F160(z), Nat.add(q, 4n), Nat.add(4n, q), Arr.C4.Nat.add_comm(q, 4n))),
    Nt.add.le.r(640n, Sz.F160(q), U32.to_nat(y), l160))

# the closed per-chunk bound: 640 + 253952 + 9 * 253952 <= d8(317520)
# (in 2^7 units, by bignx's HCG: 640 + X = 2^7 1989, X = 2^7 1984,
# Y = 2^4 19845 and 1989 + 8 1984 + 1984 = 19845; the big values are only
# evaluated against their bounds)
def cHa() -> {{Nat.is_lt(Nat.add(640n, {X}), 1n+Arr.C4.Nat.up(7n, 1989n)) == True{{}} : Bool}}:
  {{==}}

def cHx() -> {{Nat.is_lt({X}, 1n+Arr.C4.Nat.up(7n, 1984n)) == True{{}} : Bool}}:
  {{==}}

def cHy() -> {{Nat.is_lt({Hc}, Arr.C4.Nat.up(4n, 19845n)) == False{{}} : Bool}}:
  {{==}}

def cHs() -> {{Nat.is_lt(Nat.add(1989n, Nat.add(Ta.d8(1984n), 1984n)), 1n+19845n) == True{{}} : Bool}}:
  {{==}}

def cHc() -> {{Nat.is_lt(Nat.add(Nat.add(640n, {X}), Nat.add(Ta.d8({X}), {X})), 1n+Ta.d8({Hc})) == True{{}} : Bool}}:
  Bx.HCG({X}, {Hc}, 1989n, 1984n, 19845n, cHa(), cHx(), cHy(), cHs())

# W by its definition (generic, so callers compare it syntactically)
def WF(+F: Nat, +L: Nat, +Xb: Nat, +h: {{Nat.is_lt(Nat.add(Sz.F160(F), Nat.add(Ta.d8(L), L)), 1n+Xb) == True{{}} : Bool}}) -> {{Nat.is_lt(Sz.W(F, L), 1n+Xb) == True{{}} : Bool}}:
  h

# W's value from the fuel and length bounds
def WB(+F: Nat, +L: Nat, +hF: {{Nat.is_lt(Sz.F160(F), 1n+Nat.add(640n, L)) == True{{}} : Bool}}, +hL: {{Nat.is_lt(L, 1n+{X}) == True{{}} : Bool}}) -> {{Nat.is_lt(Sz.W(F, L), 1n+Ta.d8({Hc})) == True{{}} : Bool}}:
  Nt.le.trans(Sz.W(F, L), Nat.add(Nat.add(640n, {X}), Nat.add(Ta.d8({X}), {X})), Ta.d8({Hc}), WF(F, L, Nat.add(Nat.add(640n, {X}), Nat.add(Ta.d8({X}), {X})), Nt.add.le(Sz.F160(F), Nat.add(Ta.d8(L), L), Nat.add(640n, {X}), Nat.add(Ta.d8({X}), {X}), Nt.le.trans(Sz.F160(F), Nat.add(640n, L), Nat.add(640n, {X}), hF, Nt.add.le.r(640n, L, {X}, hL)), Nt.add.le(Ta.d8(L), L, Ta.d8({X}), {X}, Sz.D8U(L, {X}, hL), hL))), cHc())
""")
Y = f"U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) : U32))"
Yt = "((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) : U32)"
eY = f"Arr.BP.U.sub((C.ce(0, n, k) - C.cb(0, k) : U32), (C.cs(0, k) - C.cb(0, k) : U32), Nt.le.flip({B0}, {Nn}, E6.SLN(k, n, hS)))"
hlets = "\n".join(lets)
out.append(f"""# the bits budget at a chunk's start (generic, so callers compare it syntactically)
def HY0(+Wv: Nat) -> {{Nat.is_lt(Nat.add(Ta.d8(Sk.hn(Wr.aw.h(Wr.AW{{[], 65536, 0, 0, 0}}))), Wv), 1n+Wv) == True{{}} : Bool}}:
  Nt.le.refl(Wv)

# chunk k's final writer, given its run's mend and DFQ
def WKB({P}, +Q: Nat, +good: U32, {HS}, {HH}, +hr: W4.HRK({PA}), +hend: {HENDT}) -> {BRYt}:
  +hz = {fix(hz)}
  +hdn = {fix(hdn)}
  +hm = {fix(hm)}
  +hL = {fix(hL)}
  Hk.BKY({runlf}, {fix(HYV)}, {fix(STV)}, good, Es.EDK(slow), hend, {Wst}, HY0({Wst}),
    W3.DFQI({fix(run(''))}, {fix(HYV)}, {{==}}, {fix(STV)}, {{==}}))

# Exported: chunk k's final writer and its bits bound, from its room budget
def WKY({P}, +Q: Nat, +good: U32, {HS}, {HH}, +hr: W4.HRK({PA})) -> {BRYt}:
{hlets}
  +hz = {fix(hz)}
  +hdn = {fix(hdn)}
  +hm = {fix(hm)}
  +hL = {fix(hL)}
  WKB({PA}, Q, good, hS, {HHA}, hr, hend)

""")
out.append(f"""# the final writer's bytes from its bits bound
def HHC(+k: U32, +n: U32, {HS}, +af: Wr.AW, +hY: {{Nat.is_lt(Ta.d8(Sk.hn(Wr.aw.h(af))), 1n+{Wst}) == True{{}} : Bool}}) -> {{Nat.is_lt(Sk.hn(Wr.aw.h(af)), 1n+{Hc}) == True{{}} : Bool}}:
  Sz.D8L(Sk.hn(Wr.aw.h(af)), {Hc}, Nt.le.trans(Ta.d8(Sk.hn(Wr.aw.h(af))), {Wst}, Ta.d8({Hc}), hY,
                  WB({F0}, Nat.sub({Nn}, {B0}), Nt.le.rwb(Sz.F160({F0}), Nat.add(640n, {Y}), Nat.add(640n, Nat.sub({Nn}, {B0})), Equal.cong(Nat, Nat, z => Nat.add(640n, z), {Y}, Nat.sub({Nn}, {B0}), {eY}), FB2({Yt}, Nt.le.lt(Nat.add({Y}, 3n), Nat.add({Nn}, 3n), Arr.AR.P2(19n), Nt.add.le.l({Y}, {Nn}, 3n, Nt.le.rw({Y}, Nat.sub({Nn}, {B0}), {Nn}, {eY}, C2.sub.le0({Nn}, {B0}))), E6.HNB(k, n, hS)))), R18.CHL(k, n, hS))))

# the chunk's Sink from its final writer
def LKM({P}, +Q: Nat, +good: U32, {HS}, +hdm4: {{Nat.is_lt(4n+dm, 32n) == True{{}} : Bool}}, +h36: {{Nat.is_lt(36n, Lk.Bd(dm)) == True{{}} : Bool}}, r: {BRYt})
    -> {instl(lkac, dict(t=tk, start=startk, n=nk, dd=ddk, last=lastk, Hc=Hc))}:
  match r:
    case (+af, r1):
      match r1:
        case (+ebw, r2):
          match r2:
            case (+hw, hY):
              LKAY({tk}, 17n, {[l for l in lets if l.startswith('  +h = ')][0][len('  +h = '):]}, {{==}}, {startk}, {nk}, {ddk}, {lastk}, good, lazy, nice, ch, slow, {hbk}, dm, hdm4, h36, af, ebw, hw, {Hc},
                HHC(k, n, hS, af, hY))

# the chunk's run as compress calls it (generic in the bound)
def CKR({P}, +good: U32, +Xb: Nat, +h: {instl(lkac, dict(t=tk, start=startk, n=nk, dd=ddk, last=lastk, Hc=Hc)).replace(f"Nat.add({Hc}, 11n)", "Xb")[1:-1].join(["{{", "}}"]) if False else "{"+instl(lkac, dict(t=tk, start=startk, n=nk, dd=ddk, last=lastk, Hc=Hc)).replace(f"Nat.add(({Hc}), 11n)", "Xb")[1:-1]+"}"})
    -> {concl[len('    -> '):].replace(f"Nat.add({Hc}, 11n)", "Xb")}:
  C.RK.lt({tk}, {startk}, {nk}, {ddk}, {lastk}, D.Cf{{good, lazy, nice, ch, slow}}, Xb, h)

# Exported: chunk k of compress's chunk list holds fewer than Hc + 11 bytes, from its room budget
def LKKY({P}, +Q: Nat, +good: U32, {HS}, {HH}, +hdm4: {{Nat.is_lt(4n+dm, 32n) == True{{}} : Bool}}, +h36: {{Nat.is_lt(36n, Lk.Bd(dm)) == True{{}} : Bool}}, +hr: W4.HRK({PA}))
    -> {concl[len('    -> '):]}:
  CKR({PA}, good, Nat.add({Hc}, 11n), LKM({PA}, Q, good, hS, hdm4, h36, WKY({PA}, Q, good, hS, {HHA}, hr)))
""")
LN = concl[len('    -> {'):-1]
LNx = LN.replace(f"Nat.add({Hc}, 11n)", "Nat.add(x, 11n)")
LNH = LN.replace(f"Nat.add({Hc}, 11n)", "Nat.add(Hcv, 11n)")
T1 = "{Nat.is_lt(4n+dm, 32n) == True{} : Bool}"; T2 = "{Nat.is_lt(36n, Lk.Bd(dm)) == True{} : Bool}"
out.append("# Exported: LKKY with the bound as a variable (so sums over chunks never unfold it)\n"
  + "def LKKG(" + P + ", +Q: Nat, +good: U32, " + HS + ", " + HH + ", +hdm4: " + T1 + ", +h36: " + T2 + ", +Hcv: Nat, +eH: {" + Hc + " == Hcv : Nat}, +hr: W4.HRK(" + PA + "))\n"
  + "    -> {" + LNH + "}:\n"
  + "  Equal.trans(Bool, " + LNH.split(" == True")[0] + ", " + LN.split(" == True")[0] + ", True{}, Equal.cong(Nat, Bool, x => " + LNx.split(" == True")[0] + ", Hcv, " + Hc + ", Equal.sym(Nat, " + Hc + ", Hcv, eH)), LKKY(" + PA + ", Q, good, hS, " + HHA + ", hdm4, h36, hr))\n")
open(sys.argv[1], "w").write("\n".join(out))
