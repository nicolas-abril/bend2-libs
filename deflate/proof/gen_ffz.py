# python3 gen_ffz.py > ffz.bend
# One step of the fast loop on any bits (the far induction, S5): from a
# state of view V (fview's WF on the cyclic list) with 180 bits or more,
# the step (refill, a fast table entry, whatever it holds) takes at most
# 52 bits and leaves a state of the rest's view, stop 0, 1, 2 or 3.
import re, os
here = os.path.dirname(os.path.abspath(__file__))
fsym = open(os.path.join(here, "fsym.bend")).read()
te = fsym[fsym.index("def TE("):]
te = te[:te.index("\n\n")]
TEL = [l for l in te.split("\n")[1:] if re.match(r"  \+(td|tp|tm|tdl|t9|tn0|tv|tn) [=:]", l)]
TEL = "\n".join(TEL).replace("Ft.FT.eq", "Ft.FT.eq")
SUB = {
  "@CY@": "Fc.cy(d, rs, E)",
  "@A@": "Arr.AR.toArr(Pk.packr(d, rs))",
  "@F1@": "Fs.FA(Lt1, l1, nU1, False{})",
  "@F2@": "Fs.FA(Lt2, l2, nU2, True{})",
  "@G@": "+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32",
  "@GA@": "d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb",
  "@LB@": "List<&2, Bool>",
  "@Z@": "Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{})",
}
def R(s):
    for k, v in SUB.items():
        s = s.replace(k, v)
    return s
def WF(ip, lo, hi, bc, V): return R(f"Fv.WF(@CY@, E, {ip}, {lo}, {hi}, {bc}, {V})")
def FZ(ip, lo, hi, bc, out, pos, s, ln): return R(f"F.Fz{{@A@, {ip}, {lo}, {hi}, {bc}, @F1@, @F2@, {out}, {pos}, {s}, {ln}}}")
def isT(x): return "{" + x + " == True{} : Bool}"
def isF(x): return "{" + x + " == False{} : Bool}"
def eq(a, b, t): return "{" + a + " == " + b + " : " + t + "}"
def BL(x): return f"S.blen({x})"
o = []
P = lambda s: o.append(R(s))

ZP = "-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: @LB@, -F1: Array<U32>, -F2: Array<U32>"
def ZC(name, s, ln, cb, extra=""):
    lnf = "+len: U32, " if ln == "len" else ""
    return (f"  {name}{{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, {lnf}+V2: @LB@, +c: Nat, +hc: {isT(f'Nat.is_lt(c, {cb})')}, +hL: {eq(f'Nat.add(c, {BL('V2')})', BL('V'), 'Nat')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V2')}, "
            f"he: {eq('x', 'F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, ' + s + ', ' + ln + '}', 'F.Fz')}}}\n")
P(f'''# One step of the fast loop on any bits (the far induction, S5): from a
# state whose view V (fview's WF on fviewc's cyclic list) has 180 bits or
# more, a step (refill, then the fast tables' entries, whatever they hold)
# takes at most 52 bits and leaves a state of the rest's view: stop 0 (go
# on), 1 (end of block, <= 15 bits), 2 (a slow symbol, no bits) or 3 (a
# slow distance after a length, <= 22 bits). No token is named.
# python3 gen_ffz.py > ffz.bend
import Base
import ./spec.bend as S
import ./rbits.bend as RB
import ./reader.bend as Rd
import ./hcnt.bend as K
import ./htab.bend as T
import ./hft.bend as Ft
import ./hrich.bend as Hr
import ./henc.bend as En
import ./hblock.bend as Hb
import ./fsym.bend as Fs
import ./fview.bend as Fv
import ./fviewc.bend as Fc
import ./floop.bend as Fl
import ./floopc.bend as Flc
import ./ffs.bend as Ffs
import ./sv6.bend as V6
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/amod.bend as Am
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# The step's result
# -----------------
type Z<{ZP}, -x: F.Fz> is Type:
''' + ZC("Z0", "0", "0", "53n") + ZC("Z1", "1", "0", "16n") + ZC("Z2", "2", "0", "1n") + ZC("Z3", "3", "len", "23n") + f'''
def Z.tr({ZP}, -x: F.Fz, -y: F.Fz, +q: {eq('x', 'y', 'F.Fz')}, h: Z<d, rs, E, V, F1, F2, y>) -> Z<d, rs, E, V, F1, F2, x>:
  match h:
''')
for name, s, ln in (("Z0", "0", "0"), ("Z1", "1", "0"), ("Z2", "2", "0"), ("Z3", "3", "len")):
    lnf = "+len, " if ln == "len" else ""
    lna = "len, " if ln == "len" else ""
    tgt = "F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, " + s + ", " + ln + "}"
    P(f"    case {name}{{+ip, +lo, +hi, +bc, out, +pos, {lnf}+V2, +c, +hc, +hL, +hw, he}}:\n      {name}{{ip, lo, hi, bc, out, pos, {lna}V2, c, hc, hL, hw, Equal.trans(F.Fz, x, y, {tgt}, q, he)}}\n")
P(f'''
# Numbers
# -------
def NL0(+B: Nat) -> {isF('Nat.is_lt(B, 0n)')}:
  match B:
    case 0n:
      {{==}}
    case 1n+(+b):
      {{==}}

# B >= X and T <= X: B >= T
def NLT(+T: Nat, +X: Nat, +B: Nat, +h1: {isF('Nat.is_lt(B, X)')}, +h2: {isT('Nat.is_lt(T, 1n+X)')}) -> {isF('Nat.is_lt(B, T)')}:
  match T X B:
    case 0n X B:
      NL0(B)
    case 1n+(+t) 0n B:
      Nt.clash.lt0({isF('Nat.is_lt(B, 1n+t)')}, t, h2)
    case 1n+(+t) 1n+(+x) 0n:
      Nt.clash.ft({isF('Nat.is_lt(0n, 1n+t)')}, Equal.sym(Bool, True{{}}, False{{}}, h1))
    case 1n+(+t) 1n+(+x) 1n+(+b):
      NLT(t, x, b, h1, h2)

# two small numbers add in U32 as in Nat
def ADDN(+a: U32, +b: U32, +ha: {isT('Nat.is_lt(U32.to_nat(a), Arr.AR.P2(9n))')}, +hb: {isT('Nat.is_lt(U32.to_nat(b), Arr.AR.P2(9n))')}) -> {eq('U32.to_nat((a + b : U32))', 'Nat.add(U32.to_nat(a), U32.to_nat(b))', 'Nat')}:
  Arr.BP.U.add(a, b, Arr.BP.lt.trans(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.AR.P2(10n), Arr.C4.Nat.up(32n, 1n), Nt.dbl.p2(9n, Nat.add(U32.to_nat(a), U32.to_nat(b)), Nt.addlt(U32.to_nat(a), U32.to_nat(b), Arr.AR.P2(9n), Nt.lt.succ(U32.to_nat(a), Arr.AR.P2(9n), ha), hb)), Nt.p2up(10n, 32n, {{==}})))

# The bits
# --------
# the first k bits of a list of k or more
def SPLa(+k: Nat, +V: @LB@, +h: {isF('Nat.is_lt(S.blen(V), k)')}) -> {eq('S.app(RB.pre(k, V), RB.suf(k, V))', 'V', '@LB@')}:
  match k V:
    case 0n V:
      {{==}}
    case 1n+(+j) Nil{{}}:
      Nt.clash.ft({eq('S.app(RB.pre(1n+j, []), RB.suf(1n+j, []))', '[]', '@LB@')}, Equal.sym(Bool, True{{}}, False{{}}, h))
    case 1n+(+j) Con{{+x, +t}}:
      Equal.cong(@LB@, @LB@, z => Con{{x, z}}, S.app(RB.pre(j, t), RB.suf(j, t)), t, SPLa(j, t, h))

def SPLb(+k: Nat, +V: @LB@, +h: {isF('Nat.is_lt(S.blen(V), k)')}) -> {eq('S.blen(RB.pre(k, V))', 'k', 'Nat')}:
  match k V:
    case 0n V:
      {{==}}
    case 1n+(+j) Nil{{}}:
      Nt.clash.ft({eq('S.blen(RB.pre(1n+j, []))', '1n+j', 'Nat')}, Equal.sym(Bool, True{{}}, False{{}}, h))
    case 1n+(+j) Con{{+x, +t}}:
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(RB.pre(j, t)), j, SPLb(j, t, h))

# a view moved along an equation
def WFT(+rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +V: @LB@, +W: @LB@, +e: {eq('V', 'W', '@LB@')}, +h: Fv.WF(rs, E, ip, lo, hi, bc, V)) -> Fv.WF(rs, E, ip, lo, hi, bc, W):
  %e : Fv.WF(rs, E, ip, lo, hi, bc, _)
  h

def TKG.b(+d: Nat, +rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +t: U32, +T: Nat, +ht: {eq('U32.to_nat(t)', 'T', 'Nat')}, +K: Nat, +hTK: {isT('Nat.is_lt(T, 1n+K)')}, +hK: {isT('Nat.is_lt(K, 32n)')}, +hb: {isF('Nat.is_lt(U32.to_nat(bc), 32n)')}, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), Nat.add(K, 128n))')}, +h: {WF('ip', 'lo', 'hi', 'bc', 'V')}, +s1: {eq('S.app(RB.pre(T, V), RB.suf(T, V))', 'V', '@LB@')}, +s2: {eq('S.blen(RB.pre(T, V))', 'T', 'Nat')}) -> Sigma<&2, &2, @LB@, V2 => Sigma<&2, &2, {eq('Nat.add(T, S.blen(V2))', 'S.blen(V)', 'Nat')}, _ => {WF('ip', 'F.fun(lo, hi, t)', 'U32.shrn(hi, U32.to_nat(t))', '(bc - t : U32)', 'V2')}>>:
  +a = RB.pre(T, V)
  +V2 = RB.suf(T, V)
  +e1 : {eq('Nat.add(T, S.blen(V2))', 'S.blen(V)', 'Nat')} = Equal.trans(Nat, Nat.add(T, S.blen(V2)), Nat.add(S.blen(a), S.blen(V2)), S.blen(V), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(V2)), T, S.blen(a), Equal.sym(Nat, S.blen(a), T, s2)), Equal.trans(Nat, Nat.add(S.blen(a), S.blen(V2)), S.blen(S.app(a, V2)), S.blen(V), Equal.sym(Nat, S.blen(S.app(a, V2)), Nat.add(S.blen(a), S.blen(V2)), RB.app.len(a, V2)), Equal.cong(@LB@, Nat, z => S.blen(z), S.app(a, V2), V, s1)))
  +hT32 : {isT('Nat.is_lt(T, 32n)')} = Nt.le.lt(T, K, 32n, hTK, hK)
  +hTb = NLT(T, 32n, U32.to_nat(bc), hb, Nt.lt.le1(T, 32n, hT32))
  +hR2 = Ffs.GEs(T, S.blen(V2), S.blen(V), K, 128n, e1, hR, hTK)
  +hw2 = WFT(@CY@, E, ip, lo, hi, bc, V, S.app(a, V2), Equal.sym(@LB@, S.app(a, V2), V, s1), h)
  (V2, (e1, Fv.TK(@CY@, E, ip, lo, hi, bc, t, T, Nat.sub(31n, T), ht, Fs.AS(T, 31n, hT32), a, V2, s2, hTb, hR2, hw2)))

# Exported: the loop takes t (T <= K <= 31 bits) off a view of K + 128 bits or more
def TKG(+d: Nat, +rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +t: U32, +T: Nat, +ht: {eq('U32.to_nat(t)', 'T', 'Nat')}, +K: Nat, +hTK: {isT('Nat.is_lt(T, 1n+K)')}, +hK: {isT('Nat.is_lt(K, 32n)')}, +hb: {isF('Nat.is_lt(U32.to_nat(bc), 32n)')}, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), Nat.add(K, 128n))')}, +h: {WF('ip', 'lo', 'hi', 'bc', 'V')}) -> Sigma<&2, &2, @LB@, V2 => Sigma<&2, &2, {eq('Nat.add(T, S.blen(V2))', 'S.blen(V)', 'Nat')}, _ => {WF('ip', 'F.fun(lo, hi, t)', 'U32.shrn(hi, U32.to_nat(t))', '(bc - t : U32)', 'V2')}>>:
  +a = RB.pre(T, V)
  +V2 = RB.suf(T, V)
  +hTV = NLT(T, Nat.add(K, 128n), S.blen(V), hR, Nt.le.trans(T, K, Nat.add(K, 128n), hTK, Nt.le.addr(K, 128n)))
  TKG.b(d, rs, E, ip, lo, hi, bc, t, T, ht, K, hTK, hK, hb, V, hR, h, SPLa(T, V, hTV), SPLb(T, V, hTV))

# The tables
# ----------
# Exported: a fast table holds some entry at any index
def TG(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +hQ: {{S.p2(15n) == Q : Nat}}, +ht: {isT('Hb.tbv(dl, Lt, l, nU, Q)')}, +dist: Bool, +b: U32) -> Sigma<&2, &2, U32, e => {eq('Array.get(U32, Fs.FA(Lt, l, nU, dist), b)', '(Fs.FA(Lt, l, nU, dist), e)', 'Array<U32> & U32')}>:
''' + TEL + f'''
+kd = D.tk_of(dist, nU)
+e : {eq('Fs.FA(Lt, l, nU, dist)', 'Arr.AR.toArr(Ft.FTt(kd, l, dl, Lt))', 'Array<U32>')} = Ft.FT.eq(kd, dl, td, Lt, tp, l, tm, tdl, nU, tn)
+hp : {isT('Arr.AR.perf(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt))')} = Hr.fl.perf(kd, S.lenl(l), 0n, l, dl, Lt, En.NXT(l), Ft.Ct(Ft.Rt(kd), D.tk_miss(kd)), 0, Ft.Ct.perf(Ft.Rt(kd), D.tk_miss(kd)))
+hr : {isT('Nat.is_lt(Ft.Rt(kd), 32n)')} = Nt.lt.le2(Ft.Rt(kd), 15n, 32n, Ft.rt15(kd), {{==}})
(Arr.AR.A.at(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt), U32.to_nat(U32.and(b, U32.sub(Arr.AR.A.pow(Ft.Rt(kd)), 1)))), Am.GET(Ft.Rt(kd), Fs.FA(Lt, l, nU, dist), Ft.FTt(kd, l, dl, Lt), e, hp, hr, b))
''')

# The step
# --------
ST = "@G@, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: " + isF("Nat.is_lt(U32.to_nat(bc), 32n)")
STA = "@GA@, ip, lo, hi, bc, hb"
GE = "V6.GE.tr"
def ZT(x): return "@Z@, " + x + ">"
TKR = lambda T, ip, lo, hi, bc, t, B="V": "Sigma<&2, &2, @LB@, V2 => Sigma<&2, &2, " + eq(f"Nat.add({T}, S.blen(V2))", f"S.blen({B})", "Nat") + ", _ => " + WF(ip, f"F.fun({lo}, {hi}, {t})", f"U32.shrn({hi}, U32.to_nat({t}))", f"({bc} - {t} : U32)", "V2") + ">>"
LEN = "(((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(U32.and(e, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e, 13n), 7))) - 1)) : U32)"
DIST = "(((e2 >> 4n) .&. 65535) + (U32.shrn(lo2, U32.to_nat(U32.and(e2, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))) - 1)) : U32)"
TL = "U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7))"
TLN = "Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7)))"
T2 = "U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15))"
T2N = "Nat.add(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)))"
P(f"""
# a copy's output, whatever it is
def ZCP(cf: F.Cf, -d: Nat, +rs: List<&2, U32>, -E: Nat, -V: @LB@, -F1: Array<U32>, -F2: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +pos: U32, +V2: @LB@, +c: Nat, +hc: {isT('Nat.is_lt(c, 53n)')}, +hL: {eq('Nat.add(c, S.blen(V2))', 'S.blen(V)', 'Nat')}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2)) -> Z<d, rs, E, V, F1, F2, F.fz_copied(cf, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, pos)>:
  match cf:
    case F.Cf{{w}}:
      Z0{{ip, lo, hi, bc, w, pos, V2, c, hc, hL, hw, {{==}}}}

# a distance's entry: its bits (<= 30), or stop 3
def DSTt({ST}, -out: Array<U32>, +pos: U32, +len: U32, +e2: U32, +dist: U32, +V: @LB@, +T: Nat, +hTK: {isT('Nat.is_lt(T, 1n+22n)')}, +V1: @LB@, +e1: {eq('Nat.add(T, S.blen(V1))', 'S.blen(V)', 'Nat')}, +T2: Nat, +hT2: {isT('Nat.is_lt(T2, 1n+30n)')}, +r: {TKR('T2', 'ip', 'lo', 'hi', 'bc', T2, 'V1')}) -> {ZT(f"F.fz_dist(True{{}}, @A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, len, e2, dist)")}:
  match r:
    case (+V3, +r1):
      match r1:
        case (+e3, +hw3):
          +hL : {eq('Nat.add(Nat.add(T, T2), S.blen(V3))', 'S.blen(V)', 'Nat')} = Equal.trans(Nat, Nat.add(Nat.add(T, T2), S.blen(V3)), Nat.add(T, Nat.add(T2, S.blen(V3))), S.blen(V), Fv.aas(T, T2, S.blen(V3)), Equal.trans(Nat, Nat.add(T, Nat.add(T2, S.blen(V3))), Nat.add(T, S.blen(V1)), S.blen(V), Equal.cong(Nat, Nat, z => Nat.add(T, z), Nat.add(T2, S.blen(V3)), S.blen(V1), e3), e1))
          ZCP(F.copy(Bool.and(U32.is_ge(dist, 20), U32.is_le((dist + 3 : U32), pos)), out, pos, len, dist), d, rs, E, V, @F1@, @F2@, ip, F.fun(lo, hi, {T2}), U32.shrn(hi, U32.to_nat({T2})), (bc - {T2} : U32), (pos + len : U32), V3, Nat.add(T, T2), Nt.add.le(T, T2, 22n, 30n, hTK, hT2), hL, hw3)

def DST(hit: Bool, {ST}, -out: Array<U32>, +pos: U32, +len: U32, +e2: U32, +dist: U32, +V: @LB@, +T: Nat, +hTK: {isT('Nat.is_lt(T, 1n+22n)')}, +V1: @LB@, +e1: {eq('Nat.add(T, S.blen(V1))', 'S.blen(V)', 'Nat')}, +hR1: {isF('Nat.is_lt(S.blen(V1), 158n)')}, +hw1: {WF('ip', 'lo', 'hi', 'bc', 'V1')}) -> {ZT("F.fz_dist(hit, @A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, len, e2, dist)")}:
  match hit:
    case True{{}}:
      +hle = Am.UMlt(e2, 15, 4n, {{==}})
      +hxe = Am.UMlt(U32.shrn(e2, 20n), 15, 4n, {{==}})
      +hT = ADDN(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15), Nt.lt.le2(U32.to_nat(U32.and(e2, 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hle, {{==}}), Nt.lt.le2(U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hxe, {{==}}))
      +hT2 : {isT('Nat.is_lt(' + T2N + ', 1n+30n)')} = Nt.add.le(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)), 15n, 15n, hle, hxe)
      DSTt({STA}, out, pos, len, e2, dist, V, T, hTK, V1, e1, {T2N}, hT2, TKG(d, rs, E, ip, lo, hi, bc, {T2}, {T2N}, hT, 30n, hT2, {{==}}, hb, V1, {GE}(S.blen(V1), 158n, Nat.add(30n, 128n), hR1, {{==}}), hw1))
    case False{{}}:
      Z3{{ip, lo, hi, bc, out, pos, len, V1, T, hTK, e1, hw1, {{==}}}}

# the distance table's entry
def LENw({ST}, -out: Array<U32>, +pos: U32, +len: U32, +V: @LB@, +T: Nat, +hTK: {isT('Nat.is_lt(T, 1n+22n)')}, +V1: @LB@, +e1: {eq('Nat.add(T, S.blen(V1))', 'S.blen(V)', 'Nat')}, +hR1: {isF('Nat.is_lt(S.blen(V1), 158n)')}, +hw1: {WF('ip', 'lo', 'hi', 'bc', 'V1')}, +g: Sigma<&2, &2, U32, e2 => {eq('Array.get(U32, @F2@, lo)', '(@F2@, e2)', 'Array<U32> & U32')}>) -> {ZT("F.fz_dent(Array.get(U32, @F2@, lo), @A@, ip, lo, hi, bc, @F1@, out, pos, len, mb)")}:
  match g:
    case (+e2, +qg):
      +lo2 = lo
      Z.tr(d, rs, E, V, @F1@, @F2@, F.fz_dent(Array.get(U32, @F2@, lo), @A@, ip, lo, hi, bc, @F1@, out, pos, len, mb), F.fz_dent((@F2@, e2), @A@, ip, lo, hi, bc, @F1@, out, pos, len, mb), Equal.cong(Array<U32> & U32, F.Fz, z => F.fz_dent(z, @A@, ip, lo, hi, bc, @F1@, out, pos, len, mb), Array.get(U32, @F2@, lo), (@F2@, e2), qg), DST(Bool.and(U32.is_lt(e2, 16777216), U32.is_le(({DIST} + mb : U32), pos)), {STA}, out, pos, len, e2, {DIST}, V, T, hTK, V1, e1, hR1, hw1))

# after a length: a refill
def LENv(@G@, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -out: Array<U32>, +pos: U32, +len: U32, +V: @LB@, +T: Nat, +hTK: {isT('Nat.is_lt(T, 1n+22n)')}, +V1: @LB@, +e1: {eq('Nat.add(T, S.blen(V1))', 'S.blen(V)', 'Nat')}, +hR1: {isF('Nat.is_lt(S.blen(V1), 158n)')}, +r: Sigma<&2, &2, Fl.WS, v => Sigma<&2, &2, {eq('F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32))', 'F.Rf{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}', 'F.Rf')}, _ => Sigma<&2, &2, {isF('Nat.is_lt(U32.to_nat(Fl.wbc(v)), 32n)')}, _ => {WF('Fl.wip(v)', 'Fl.wlo(v)', 'Fl.whi(v)', 'Fl.wbc(v)', 'V1')}>>>) -> {ZT("F.fz_dref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, len, mb)")}:
  match r:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +hw2):
              Z.tr(d, rs, E, V, @F1@, @F2@, F.fz_dref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, len, mb), F.fz_dref(F.Rf{{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}}, @F1@, @F2@, out, pos, len, mb), Equal.cong(F.Rf, F.Fz, z => F.fz_dref(z, @F1@, @F2@, out, pos, len, mb), F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), F.Rf{{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}}, q1), LENw(@GA@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), q2, out, pos, len, V, T, hTK, V1, e1, hR1, hw2, TG(dl2, Lt2, l2, nU2, Q, hQ, ht2, True{{}}, Fl.wlo(v))))

# a length's bits (<= 22) taken
def LENu({ST}, -out: Array<U32>, +pos: U32, +e: U32, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +hTK: {isT('Nat.is_lt(' + TLN + ', 1n+22n)')}, +r: {TKR(TLN, 'ip', 'lo', 'hi', 'bc', TL)}) -> {ZT("F.fz_dref(F.refill(@A@, ip, F.fun(lo, hi, " + TL + "), U32.shrn(hi, U32.to_nat(" + TL + ")), (bc - " + TL + " : U32), U32.is_lt((bc - " + TL + " : U32), 32)), @F1@, @F2@, out, pos, " + LEN + ", mb)")}:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          +hR1 = Ffs.GEs({TLN}, S.blen(V1), S.blen(V), 22n, 158n, e1, hR, hTK)
          LENv(@GA@, ip, F.fun(lo, hi, {TL}), U32.shrn(hi, U32.to_nat({TL})), (bc - {TL} : U32), out, pos, {LEN}, V, {TLN}, hTK, V1, e1, hR1, Flc.RFX(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, 0n, {{==}}, {{==}}, Fl.WS{{ip, F.fun(lo, hi, {TL}), U32.shrn(hi, U32.to_nat({TL})), (bc - {TL} : U32)}}, V1, {GE}(S.blen(V1), 158n, 128n, hR1, {{==}}), hw1))

# the end of block's bits (<= 15)
def EOBu({ST}, -out: Array<U32>, +pos: U32, +e: U32, +V: @LB@, +hle: {isT('Nat.is_lt(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n))')}, +r: {TKR('U32.to_nat(U32.and(e, 15))', 'ip', 'lo', 'hi', 'bc', 'U32.and(e, 15)')}) -> {ZT("F.Fz{@A@, ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), @F1@, @F2@, out, pos, 1, 0}")}:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          Z1{{ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), out, pos, V1, U32.to_nat(U32.and(e, 15)), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {{==}}), e1, hw1, {{==}}}}

# a literal's bits (<= 15)
def LITu({ST}, -out: Array<U32>, +pos: U32, +e: U32, +V: @LB@, +hle: {isT('Nat.is_lt(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n))')}, +r: {TKR('U32.to_nat(U32.and(e, 15))', 'ip', 'lo', 'hi', 'bc', 'U32.and(e, 15)')}) -> {ZT("F.Fz{@A@, ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), @F1@, @F2@, F.put(out, pos, U32.shrn(e, 4n)), (pos + 1 : U32), 0, 0}")}:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          Z0{{ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), F.put(out, pos, U32.shrn(e, 4n)), (pos + 1 : U32), V1, U32.to_nat(U32.and(e, 15)), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 53n, hle, {{==}}), e1, hw1, {{==}}}}

# a length, the end of block, or a miss (stop 2)
def LENS(hit: Bool, eob: Bool, {ST}, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V')}, -out: Array<U32>, +pos: U32, +e: U32) -> {ZT("F.fz_len(hit, eob, @A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, e, mb)")}:
  match hit eob:
    case True{{}} False{{}}:
      +hle = Am.UMlt(e, 15, 4n, {{==}})
      +hxe = Am.UMlt(U32.shrn(e, 13n), 7, 3n, {{==}})
      +hT = ADDN(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hle, {{==}}), Nt.lt.le2(U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), Arr.AR.P2(3n), Arr.AR.P2(9n), hxe, {{==}}))
      +hTK : {isT('Nat.is_lt(' + TLN + ', 1n+22n)')} = Nt.add.le(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), 15n, 7n, hle, hxe)
      LENu({STA}, out, pos, e, V, hR, hTK, TKG(d, rs, E, ip, lo, hi, bc, {TL}, {TLN}, hT, 22n, hTK, {{==}}, hb, V, {GE}(S.blen(V), 180n, Nat.add(22n, 128n), hR, {{==}}), hw))
    case True{{}} True{{}}:
      +hle = Am.UMlt(e, 15, 4n, {{==}})
      EOBu({STA}, out, pos, e, V, hle, TKG(d, rs, E, ip, lo, hi, bc, U32.and(e, 15), U32.to_nat(U32.and(e, 15)), {{==}}, 15n, Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {{==}}), {{==}}, hb, V, {GE}(S.blen(V), 180n, Nat.add(15n, 128n), hR, {{==}}), hw))
    case False{{}} k:
      Z2{{ip, lo, hi, bc, out, pos, V, 0n, {{==}}, {{==}}, hw, {{==}}}}

# the literal table's entry
def SYM(c: Bool, {ST}, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V')}, -out: Array<U32>, +pos: U32, +e: U32) -> {ZT("F.fz_sym(c, @A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, e, mb)")}:
  match c:
    case True{{}}:
      +hle = Am.UMlt(e, 15, 4n, {{==}})
      LITu({STA}, out, pos, e, V, hle, TKG(d, rs, E, ip, lo, hi, bc, U32.and(e, 15), U32.to_nat(U32.and(e, 15)), {{==}}, 15n, Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {{==}}), {{==}}, hb, V, {GE}(S.blen(V), 180n, Nat.add(15n, 128n), hR, {{==}}), hw))
    case False{{}}:
      LENS(U32.is_lt(e, 131072), U32.is_eq(U32.shrn(e, 4n), 256), {STA}, V, hR, hw, out, pos, e)

def FZ1b({ST}, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V')}, -out: Array<U32>, +pos: U32, +g: Sigma<&2, &2, U32, e => {eq('Array.get(U32, @F1@, lo)', '(@F1@, e)', 'Array<U32> & U32')}>) -> {ZT("F.fz_look(Array.get(U32, @F1@, lo), @A@, ip, lo, hi, bc, @F2@, out, pos, mb)")}:
  match g:
    case (+e, +qg):
      Z.tr(d, rs, E, V, @F1@, @F2@, F.fz_look(Array.get(U32, @F1@, lo), @A@, ip, lo, hi, bc, @F2@, out, pos, mb), F.fz_look((@F1@, e), @A@, ip, lo, hi, bc, @F2@, out, pos, mb), Equal.cong(Array<U32> & U32, F.Fz, z => F.fz_look(z, @A@, ip, lo, hi, bc, @F2@, out, pos, mb), Array.get(U32, @F1@, lo), (@F1@, e), qg), SYM(U32.is_lt(e, 4096), {STA}, V, hR, hw, out, pos, e))

def FZ1a(@G@, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -out: Array<U32>, +pos: U32, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +r: Sigma<&2, &2, Fl.WS, v => Sigma<&2, &2, {eq('F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32))', 'F.Rf{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}', 'F.Rf')}, _ => Sigma<&2, &2, {isF('Nat.is_lt(U32.to_nat(Fl.wbc(v)), 32n)')}, _ => {WF('Fl.wip(v)', 'Fl.wlo(v)', 'Fl.whi(v)', 'Fl.wbc(v)', 'V')}>>>) -> {ZT("F.fz_ref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, mb)")}:
  match r:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +hw2):
              Z.tr(d, rs, E, V, @F1@, @F2@, F.fz_ref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, mb), F.fz_ref(F.Rf{{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}}, @F1@, @F2@, out, pos, mb), Equal.cong(F.Rf, F.Fz, z => F.fz_ref(z, @F1@, @F2@, out, pos, mb), F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), F.Rf{{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}}, q1), FZ1b(@GA@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), q2, V, hR, hw2, out, pos, TG(dl1, Lt1, l1, nU1, Q, hQ, ht1, False{{}}, Fl.wlo(v))))

# Exported: one step of the loop (a refill, then a table entry) from a view of 180 bits or more
def FZ1(@G@, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -out: Array<U32>, +pos: U32, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V')}) -> {ZT("F.fz_ref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, mb)")}:
  FZ1a(@GA@, ip, lo, hi, bc, out, pos, V, hR, Flc.RFX(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, 0n, {{==}}, {{==}}, Fl.WS{{ip, lo, hi, bc}}, V, {GE}(S.blen(V), 180n, 128n, hR, {{==}}), hw))
""")
# The loop
# --------
WP_ = "-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: @LB@, -F1: Array<U32>, -F2: Array<U32>, -K: Nat"
def WC(name, s, left):
    lf = "+left: Nat, " if left else ""
    lv = "left" if left else "0n"
    return (f"  {name}{{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, {lf}+V2: @LB@, +c: Nat, +hc: {isT(f'Nat.is_lt(Nat.add(c, N52({lv})), 1n+K)')}, +hL: {eq(f'Nat.add(c, {BL('V2')})', BL('V'), 'Nat')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V2')}, "
            f"he: {eq('x', 'F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, ' + s + ', len}, ' + lv + '}', 'F.Fe')}}}\n")
P("""
# 52 bits a step
def N52(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+(+j):
      Nat.add(52n, N52(j))

# the loop's result: a state of stop 0 (no fuel left), 1, 2 or 3, its view
# c bits less, c + 52 left <= K
type ZW<""" + WP_ + """, -x: F.Fe> is Type:
""" + WC("W0", "0", False) + WC("W1", "1", True) + WC("W2", "2", True) + WC("W3", "3", True) + """
def ZW.tr(""" + WP_ + """, -x: F.Fe, -y: F.Fe, +q: """ + eq('x', 'y', 'F.Fe') + """, h: ZW<d, rs, E, V, F1, F2, K, y>) -> ZW<d, rs, E, V, F1, F2, K, x>:
  match h:
""")
for name, s, left in (("W0", "0", False), ("W1", "1", True), ("W2", "2", True), ("W3", "3", True)):
    lf = "+left, " if left else ""
    la = "left, " if left else ""
    lv = "left" if left else "0n"
    tgt = "F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, " + s + ", len}, " + lv + "}"
    P(f"    case {name}{{+ip, +lo, +hi, +bc, out, +pos, +len, {lf}+V2, +c, +hc, +hL, +hw, he}}:\n      {name}{{ip, lo, hi, bc, out, pos, len, {la}V2, c, hc, hL, hw, Equal.trans(F.Fe, x, y, {tgt}, q, he)}}\n")
BND = "{" + "Nat.is_lt(Nat.add(Nat.add(ca, c1), N52(X)), 1n+K) == True{} : Bool}"
P(f"""
# the bits so far and a step's (<= 52) within the bound
def ADB(+ca: Nat, +c1: Nat, +X: Nat, +K: Nat, +hc1: {isT('Nat.is_lt(c1, 53n)')}, +hK: {isT('Nat.is_lt(Nat.add(ca, Nat.add(52n, N52(X))), 1n+K)')}) -> {BND}:
  +h1 : {isT('Nat.is_lt(Nat.add(ca, Nat.add(c1, N52(X))), 1n+Nat.add(ca, Nat.add(52n, N52(X))))')} = Nt.add.le(ca, Nat.add(c1, N52(X)), ca, Nat.add(52n, N52(X)), Nt.le.refl(ca), Nt.add.le(c1, N52(X), 52n, N52(X), hc1, Nt.le.refl(N52(X))))
  Nt.le.rw(Nat.add(Nat.add(ca, c1), N52(X)), Nat.add(ca, Nat.add(c1, N52(X))), K, Fv.aas(ca, c1, N52(X)), Nt.le.trans(Nat.add(ca, Nat.add(c1, N52(X))), Nat.add(ca, Nat.add(52n, N52(X))), K, h1, hK))

# lengths so far
def ADL(+ca: Nat, +c1: Nat, +V: @LB@, +V2: @LB@, +V0: @LB@, +hA: {eq('Nat.add(ca, S.blen(V))', 'S.blen(V0)', 'Nat')}, +hL: {eq('Nat.add(c1, S.blen(V2))', 'S.blen(V)', 'Nat')}) -> {eq('Nat.add(Nat.add(ca, c1), S.blen(V2))', 'S.blen(V0)', 'Nat')}:
  Equal.trans(Nat, Nat.add(Nat.add(ca, c1), S.blen(V2)), Nat.add(ca, Nat.add(c1, S.blen(V2))), S.blen(V0), Fv.aas(ca, c1, S.blen(V2)), Equal.trans(Nat, Nat.add(ca, Nat.add(c1, S.blen(V2))), Nat.add(ca, S.blen(V)), S.blen(V0), Equal.cong(Nat, Nat, z => Nat.add(ca, z), Nat.add(c1, S.blen(V2)), S.blen(V), hL), hA))

# the loop from a step's result z (ca bits taken before it), p fuel left
def FZR(+p: Nat, @G@, +K: Nat, +V0: @LB@, +hR0: {isF('Nat.is_lt(S.blen(V0), Nat.add(K, 180n))')}, +ca: Nat, +V: @LB@, +hA: {eq('Nat.add(ca, S.blen(V))', 'S.blen(V0)', 'Nat')}, +hK: {isT('Nat.is_lt(Nat.add(ca, Nat.add(52n, N52(p))), 1n+K)')}, -y: F.Fz, z: @Z@, y>) -> ZW<d, rs, E, V0, @F1@, @F2@, K, F.fz_loop(p, y, mb)>:
  match p z:
    case 0n Z0{{+ip, +lo, +hi, +bc, out, +pos, +V2, +c1, +hc1, +hL1, +hw1, he}}:
      ZW.tr(d, rs, E, V0, @F1@, @F2@, K, F.fz_loop(0n, y, mb), F.fz_loop(0n, {FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos', '0', '0')}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(0n, w, mb), y, {FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos', '0', '0')}, he), W0{{ip, lo, hi, bc, out, pos, 0, V2, Nat.add(ca, c1), ADB(ca, c1, 0n, K, hc1, hK), ADL(ca, c1, V, V2, V0, hA, hL1), hw1, {{==}}}})
    case 1n+(+q) Z0{{+ip, +lo, +hi, +bc, out, +pos, +V2, +c1, +hc1, +hL1, +hw1, he}}:
      +hB = ADB(ca, c1, 1n+q, K, hc1, hK)
      +hL2 = ADL(ca, c1, V, V2, V0, hA, hL1)
      +hR2 = Ffs.GEs(Nat.add(ca, c1), S.blen(V2), S.blen(V0), K, 180n, hL2, hR0, Nt.le.trans(Nat.add(ca, c1), Nat.add(Nat.add(ca, c1), N52(1n+q)), K, Nt.le.addr(Nat.add(ca, c1), N52(1n+q)), hB))
      ZW.tr(d, rs, E, V0, @F1@, @F2@, K, F.fz_loop(1n+q, y, mb), F.fz_loop(1n+q, {FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos', '0', '0')}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(1n+q, w, mb), y, {FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos', '0', '0')}, he), FZR(q, @GA@, K, V0, hR0, Nat.add(ca, c1), V2, hL2, hB, F.fz_ref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, mb), FZ1(@GA@, ip, lo, hi, bc, out, pos, V2, hR2, hw1)))
""")
for name, s, ln, W in (("Z1", "1", "0", "W1"), ("Z2", "2", "0", "W2"), ("Z3", "3", "len", "W3")):
    lnf = "+len, " if ln == "len" else ""
    for pc, pv in (("0n", "0n"), ("1n+(+q)", "1n+q")):
        st = FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos', s, ln)
        P(f"""    case {pc} {name}{{{{+ip, +lo, +hi, +bc, out, +pos, {lnf}+V2, +c1, +hc1, +hL1, +hw1, he}}}}:
      ZW.tr(d, rs, E, V0, @F1@, @F2@, K, F.fz_loop({pv}, y, mb), F.fz_loop({pv}, {st}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop({pv}, w, mb), y, {st}, he), {W}{{{{ip, lo, hi, bc, out, pos, {ln}, {pv}, V2, Nat.add(ca, c1), ADB(ca, c1, {pv}, K, Nt.lt.le2(c1, {'16n' if s=='1' else ('1n' if s=='2' else '23n')}, 53n, hc1, {{{{==}}}}), hK), ADL(ca, c1, V, V2, V0, hA, hL1), hw1, {{{{==}}}}}}}})
""".replace("{{", "{").replace("}}", "}"))
P(f"""
# Exported: the loop with p fuel from a stop-0 state of view V, |V| >= 52 p + 180
def FZW(+p: Nat, @G@, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), Nat.add(N52(p), 180n))')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V')}) -> ZW<d, rs, E, V, @F1@, @F2@, N52(p), F.fz_loop(p, {FZ('ip', 'lo', 'hi', 'bc', 'out', 'pos', '0', 'len')}, mb)>:
  match p:
    case 0n:
      W0{{ip, lo, hi, bc, out, pos, len, V, 0n, {{==}}, {{==}}, hw, {{==}}}}
    case 1n+(+q):
      +h180 = V6.GE.tr(S.blen(V), Nat.add(N52(1n+q), 180n), 180n, hR, Nt.le.nlt(180n, Nat.add(N52(1n+q), 180n), Nt.le.addl(N52(1n+q), 180n)))
      FZR(q, @GA@, N52(1n+q), V, hR, 0n, V, {{==}}, Nt.le.refl(N52(1n+q)), F.fz_ref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, mb), FZ1(@GA@, ip, lo, hi, bc, out, pos, V, h180, hw))
""")

out_ = "".join(o).rstrip("\n").split("\n")
out_ = [l.replace("-out: Array<U32>", "out: Array<U32>") if l.startswith("def ") else l for l in out_]
print("\n".join(out_))
