# python3 gen_ffp.py > ffp.bend
# Liveness (S6, source_ends; xgs 21): ffz's FZ1 (one step of the fast loop on
# any bits) with progress. A step that decodes takes bits: a literal, a
# length (then its distance or stop 3) or the end of block takes c >= 1 bits,
# since every fast entry is the miss or has a length >= 1 (lvt's TGO); a
# literal moves pos by 1, a copy by its length (< 767: base <= 511, <= 7
# extra bits). Only a slow symbol (stop 2) takes none and leaves pos.
import os
here = os.path.dirname(os.path.abspath(__file__))
SUB = {
  "@CY@": "Fc.cy(d, rs, E)",
  "@A@": "Arr.AR.toArr(Pk.packr(d, rs))",
  "@F1@": "Fs.FA(Lt1, l1, nU1, False{})",
  "@F2@": "Fs.FA(Lt2, l2, nU2, True{})",
  "@G@": "+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32",
  "@GA@": "d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb",
  "@LB@": "List<&2, Bool>",
}
def R(s):
    for k, v in SUB.items():
        s = s.replace(k, v)
    return s
def WF(ip, lo, hi, bc, V): return R(f"Fv.WF(@CY@, E, {ip}, {lo}, {hi}, {bc}, {V})")
def isT(x): return "{" + x + " == True{} : Bool}"
def isF(x): return "{" + x + " == False{} : Bool}"
def eq(a, b, t): return "{" + a + " == " + b + " : " + t + "}"
o = []
P = lambda s: o.append(R(s))

ZP = "-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: @LB@, -F1: Array<U32>, -F2: Array<U32>, -pos0: U32"
POS1 = isT("Nat.is_lt(0n, c)")
def fz(pos, s, ln): return "F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, " + pos + ", " + s + ", " + ln + "}"
CB = {"P0": "49n", "P1": "16n", "P2": "1n", "P3": "21n"}
def FIELDS(name):
    hc = f"+hc: {isT(f'Nat.is_lt(c, {CB[name]})')}, +hL: {eq('Nat.add(c, S.blen(V2))', 'S.blen(V)', 'Nat')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V2')}"
    if name == "P0":
        return (f"+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +V2: @LB@, +c: Nat, {hc}, +h1: {POS1}, +k: U32, +hk: {isT('Nat.is_lt(U32.to_nat(k), 767n)')}, +hp: {eq('pos', '(pos0 + k : U32)', 'U32')}, he: {eq('x', fz('pos', '0', '0'), 'F.Fz')}")
    if name == "P1":
        return (f"+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +V2: @LB@, +c: Nat, {hc}, +h1: {POS1}, he: {eq('x', fz('pos0', '1', '0'), 'F.Fz')}")
    if name == "P2":
        return (f"+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +V2: @LB@, +c: Nat, {hc}, he: {eq('x', fz('pos0', '2', '0'), 'F.Fz')}")
    return (f"+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +len: U32, +V2: @LB@, +c: Nat, {hc}, +h1: {POS1}, +hln: {isT('Nat.is_lt(U32.to_nat(len), 767n)')}, he: {eq('x', fz('pos0', '3', 'len'), 'F.Fz')}")
BIND = {
  "P0": ("+ip, +lo, +hi, +bc, out, +pos, +V2, +c, +hc, +hL, +hw, +h1, +k, +hk, +hp, he", "ip, lo, hi, bc, out, pos, V2, c, hc, hL, hw, h1, k, hk, hp", fz('pos', '0', '0')),
  "P1": ("+ip, +lo, +hi, +bc, out, +V2, +c, +hc, +hL, +hw, +h1, he", "ip, lo, hi, bc, out, V2, c, hc, hL, hw, h1", fz('pos0', '1', '0')),
  "P2": ("+ip, +lo, +hi, +bc, out, +V2, +c, +hc, +hL, +hw, he", "ip, lo, hi, bc, out, V2, c, hc, hL, hw", fz('pos0', '2', '0')),
  "P3": ("+ip, +lo, +hi, +bc, out, +len, +V2, +c, +hc, +hL, +hw, +h1, +hln, he", "ip, lo, hi, bc, out, len, V2, c, hc, hL, hw, h1, hln", fz('pos0', '3', 'len')),
}
P(f'''# Liveness (S6, source_ends; xgs 21): ffz's FZ1 (one step of the fast loop
# on any bits) with progress. A step that decodes takes bits: a literal, a
# length (then its distance, or stop 3) or the end of block takes c >= 1
# bits, since every fast entry is the miss or has a length >= 1 (lvt's
# TGO); a literal moves pos by 1, a copy by its length (< 767: a base <=
# 511 and <= 7 extra bits). Only a slow symbol (stop 2) takes no bits; no
# stop moves pos. Lengths only, any view (as ffz). With lvx's TGX (xgs
# 22) a length takes <= 20 bits and a whole copy <= 48.
# python3 gen_ffp.py > ffp.bend
import Base
import ./spec.bend as S
import ./hblock.bend as Hb
import ./hft.bend as Ft
import ./fsym.bend as Fs
import ./fview.bend as Fv
import ./fviewc.bend as Fc
import ./floop.bend as Fl
import ./floopc.bend as Flc
import ./ffs.bend as Ffs
import ./ffz.bend as Fz
import ./lvt.bend as Lv
import ./lvx.bend as Lx
import ./sv6.bend as V6
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/amod.bend as Am
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../fast.bend as F
import ../deflate.bend as D

# The step's result: ffz's Z, with progress (pos0 the step's pos)
# ------------------------------------------------------------------
type ZP<{ZP}, -x: F.Fz> is Type:
''' + "".join(f"  {nm}{{{FIELDS(nm)}}}\n" for nm in ("P0", "P1", "P2", "P3")) + f'''
def ZP.tr({ZP}, -x: F.Fz, -y: F.Fz, +q: {eq('x', 'y', 'F.Fz')}, h: ZP<d, rs, E, V, F1, F2, pos0, y>) -> ZP<d, rs, E, V, F1, F2, pos0, x>:
  match h:
''')
for nm in ("P0", "P1", "P2", "P3"):
    b, a, tgt = BIND[nm]
    P(f"    case {nm}{{{b}}}:\n      {nm}{{{a}, Equal.trans(F.Fz, x, y, {tgt}, q, he)}}\n")

LEN = "(((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(U32.and(e, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e, 13n), 7))) - 1)) : U32)"
TL = "U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7))"
TLN = "Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7)))"
T2 = "U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15))"
T2N = "Nat.add(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)))"
DIST = "(((e2 >> 4n) .&. 65535) + (U32.shrn(lo2, U32.to_nat(U32.and(e2, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))) - 1)) : U32)"
L1E = isT("Nat.is_lt(0n, U32.to_nat(U32.and(e, 15)))")

P(f'''
# Numbers
# -------
# a U32 not 0 is above 0
def NZ(+v: Nat, +h: {isT('Bool.not(Nat.is_eq(v, 0n))')}) -> {isT('Nat.is_lt(0n, v)')}:
  match v:
    case 0n:
      Nt.clash.ft({isT('Nat.is_lt(0n, 0n)')}, h)
    case 1n+(+k):
      {{==}}

def UNE(+a: U32, +h: {isT('U32.is_ne(a, 0)')}) -> {isT('Nat.is_lt(0n, U32.to_nat(a))')}:
  NZ(U32.to_nat(a), Equal.trans(Bool, Bool.not(Nat.is_eq(U32.to_nat(a), U32.to_nat(0))), U32.is_ne(a, 0), True{{}}, Equal.cong(Cmp, Bool, c => Bool.not(Cmp.is_eq(c)), Nat.cmp(U32.to_nat(a), U32.to_nat(0)), U32.cmp(a, 0), Arr.BP.U.cmp(a, 0)), h))

# an ok entry below M (M <= 2^31) takes bits: its low 4 bits are not 0
def OKN(c: Bool, +e: U32, +M: U32, +ec: {eq('U32.is_eq(e, 2147483648)', 'c', 'Bool')}, +hlt: {isT('U32.is_lt(e, M)')}, +hM: {isF('U32.is_lt(2147483648, M)')}, +hok: {isT('Bool.or(c, U32.is_ne(U32.and(e, 15), 0))')}) -> {L1E}:
  match c:
    case True{{}}:
      +q = Nt.ueq(e, 2147483648, ec)
      +h2 = Equal.trans(Bool, U32.is_lt(2147483648, M), U32.is_lt(e, M), True{{}}, Equal.cong(U32, Bool, z => U32.is_lt(z, M), 2147483648, e, Equal.sym(U32, e, 2147483648, q)), hlt)
      Nt.clash.ft({L1E}, Equal.trans(Bool, False{{}}, U32.is_lt(2147483648, M), True{{}}, Equal.sym(Bool, U32.is_lt(2147483648, M), False{{}}, hM), h2))
    case False{{}}:
      UNE(U32.and(e, 15), hok)

def OKE(+e: U32, +M: U32, +hlt: {isT('U32.is_lt(e, M)')}, +hM: {isF('U32.is_lt(2147483648, M)')}, +hok: {isT('Lv.ok(e)')}) -> {L1E}:
  OKN(U32.is_eq(e, 2147483648), e, M, {{==}}, hlt, hM, hok)

# more bits after some
def ADD0(+a: Nat, +b: Nat, +h: {isT('Nat.is_lt(0n, a)')}) -> {isT('Nat.is_lt(0n, Nat.add(a, b))')}:
  Nt.lt.le(a, 0n, Nat.add(a, b), h, Nt.le.addr(a, b))

# a length: a base <= 511 and <= 7 extra bits, below 767
def LNB(+e: U32, +lo: U32) -> {isT('Nat.is_lt(U32.to_nat(' + LEN + '), 767n)')}:
  +a = U32.and(U32.shrn(e, 4n), 511)
  +x = U32.and(U32.shrn(e, 13n), 7)
  +m = U32.sub(U32.shln(1, U32.to_nat(x)), 1)
  +b = U32.and(U32.shrn(lo, U32.to_nat(U32.and(e, 15))), m)
  +hx : {isT('Nat.is_lt(U32.to_nat(x), Arr.AR.P2(3n))')} = Am.UMlt(U32.shrn(e, 13n), 7, 3n, {{==}})
  +hx32 = Nt.lt.le2(U32.to_nat(x), Arr.AR.P2(3n), 32n, hx, {{==}})
  +hm : {eq('U32.to_nat(m)', 'Arr.AR.M(U32.to_nat(x))', 'Nat')} = Arr.AR.msub(U32.to_nat(x), U32.shln(1, U32.to_nat(x)), Ft.pwv(U32.to_nat(x), hx32))
  +hb : {isT('Nat.is_lt(U32.to_nat(b), Arr.AR.P2(U32.to_nat(x)))')} = Am.UMlt(U32.shrn(lo, U32.to_nat(U32.and(e, 15))), m, U32.to_nat(x), hm)
  +hb8 : {isT('Nat.is_lt(U32.to_nat(b), Arr.AR.P2(8n))')} = Arr.BP.lt.trans(U32.to_nat(b), Arr.AR.P2(U32.to_nat(x)), Arr.AR.P2(8n), hb, Arr.AR.p2.lt(U32.to_nat(x), 8n, hx))
  +hb9 : {isT('Nat.is_lt(U32.to_nat(b), Arr.AR.P2(9n))')} = Arr.BP.lt.trans(U32.to_nat(b), Arr.AR.P2(8n), Arr.AR.P2(9n), hb8, {{==}})
  +ha : {isT('Nat.is_lt(U32.to_nat(a), Arr.AR.P2(9n))')} = Am.UMlt(U32.shrn(e, 4n), 511, 9n, {{==}})
  +es = Fz.ADDN(a, b, ha, hb9)
  +hs : {isT('Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), 767n)')} = Nt.lt.add2(U32.to_nat(a), Arr.AR.P2(9n), U32.to_nat(b), 255n, ha, hb8)
  Nt.lt.rw(U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), 767n, es, hs)
''')

ST = "@G@, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: " + isF("Nat.is_lt(U32.to_nat(bc), 32n)")
STA = "@GA@, ip, lo, hi, bc, hb"
GE = "V6.GE.tr"
def ZT(x, p0="pos"): return "ZP<d, rs, E, V, @F1@, @F2@, " + p0 + ", " + x + ">"
TKR = lambda T, ip, lo, hi, bc, t, B="V": "Sigma<&2, &2, @LB@, V2 => Sigma<&2, &2, " + eq(f"Nat.add({T}, S.blen(V2))", f"S.blen({B})", "Nat") + ", _ => " + WF(ip, f"F.fun({lo}, {hi}, {t})", f"U32.shrn({hi}, U32.to_nat({t}))", f"({bc} - {t} : U32)", "V2") + ">>"
H1T = "+h1T: " + isT("Nat.is_lt(0n, T)") + ", +hln: " + isT("Nat.is_lt(U32.to_nat(len), 767n)")
P(f"""
# The step
# --------
# a copy's output, whatever it is
def ZCP(cf: F.Cf, -d: Nat, +rs: List<&2, U32>, -E: Nat, -V: @LB@, -F1: Array<U32>, -F2: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +pos: U32, +len: U32, +hln: {isT('Nat.is_lt(U32.to_nat(len), 767n)')}, +V2: @LB@, +c: Nat, +hc: {isT('Nat.is_lt(c, 49n)')}, +hL: {eq('Nat.add(c, S.blen(V2))', 'S.blen(V)', 'Nat')}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), +h1: {POS1}) -> ZP<d, rs, E, V, F1, F2, pos, F.fz_copied(cf, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, (pos + len : U32))>:
  match cf:
    case F.Cf{{w}}:
      P0{{ip, lo, hi, bc, w, (pos + len : U32), V2, c, hc, hL, hw, h1, len, hln, {{==}}, {{==}}}}

# a distance's entry: its bits (<= 30)
def DSTt({ST}, -out: Array<U32>, +pos: U32, +len: U32, +e2: U32, +dist: U32, +V: @LB@, +T: Nat, +hTK: {isT('Nat.is_lt(T, 1n+22n)')}, +hT20: {isT('Nat.is_lt(T, 1n+20n)')}, {H1T}, +V1: @LB@, +e1: {eq('Nat.add(T, S.blen(V1))', 'S.blen(V)', 'Nat')}, +T2: Nat, +hT2: {isT('Nat.is_lt(T2, 1n+30n)')}, +hT28: {isT('Nat.is_lt(T2, 1n+28n)')}, +r: {TKR('T2', 'ip', 'lo', 'hi', 'bc', T2, 'V1')}) -> {ZT(f"F.fz_dist(True{{}}, @A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, len, e2, dist)")}:
  match r:
    case (+V3, +r1):
      match r1:
        case (+e3, +hw3):
          +hL : {eq('Nat.add(Nat.add(T, T2), S.blen(V3))', 'S.blen(V)', 'Nat')} = Equal.trans(Nat, Nat.add(Nat.add(T, T2), S.blen(V3)), Nat.add(T, Nat.add(T2, S.blen(V3))), S.blen(V), Fv.aas(T, T2, S.blen(V3)), Equal.trans(Nat, Nat.add(T, Nat.add(T2, S.blen(V3))), Nat.add(T, S.blen(V1)), S.blen(V), Equal.cong(Nat, Nat, z => Nat.add(T, z), Nat.add(T2, S.blen(V3)), S.blen(V1), e3), e1))
          ZCP(F.copy(Bool.and(U32.is_ge(dist, 20), U32.is_le((dist + 3 : U32), pos)), out, pos, len, dist), d, rs, E, V, @F1@, @F2@, ip, F.fun(lo, hi, {T2}), U32.shrn(hi, U32.to_nat({T2})), (bc - {T2} : U32), pos, len, hln, V3, Nat.add(T, T2), Nt.add.le(T, T2, 20n, 28n, hT20, hT28), hL, hw3, ADD0(T, T2, h1T))

def DST(hit: Bool, {ST}, -out: Array<U32>, +pos: U32, +len: U32, +e2: U32, +dist: U32, +V: @LB@, +T: Nat, +hTK: {isT('Nat.is_lt(T, 1n+22n)')}, +hT20: {isT('Nat.is_lt(T, 1n+20n)')}, {H1T}, +V1: @LB@, +e1: {eq('Nat.add(T, S.blen(V1))', 'S.blen(V)', 'Nat')}, +hR1: {isF('Nat.is_lt(S.blen(V1), 158n)')}, +hw1: {WF('ip', 'lo', 'hi', 'bc', 'V1')}, +hxd: {isT('Lx.xdst(e2)')}) -> {ZT("F.fz_dist(hit, @A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, len, e2, dist)")}:
  match hit:
    case True{{}}:
      +hle = Am.UMlt(e2, 15, 4n, {{==}})
      +hxe = Am.UMlt(U32.shrn(e2, 20n), 15, 4n, {{==}})
      +hT = Fz.ADDN(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15), Nt.lt.le2(U32.to_nat(U32.and(e2, 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hle, {{==}}), Nt.lt.le2(U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hxe, {{==}}))
      +hT2 : {isT('Nat.is_lt(' + T2N + ', 1n+30n)')} = Nt.add.le(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)), 15n, 15n, hle, hxe)
      +hT28 : {isT('Nat.is_lt(' + T2N + ', 1n+28n)')} = Nt.add.le(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)), 15n, 13n, hle, hxd)
      DSTt({STA}, out, pos, len, e2, dist, V, T, hTK, hT20, h1T, hln, V1, e1, {T2N}, hT2, hT28, Fz.TKG(d, rs, E, ip, lo, hi, bc, {T2}, {T2N}, hT, 30n, hT2, {{==}}, hb, V1, {GE}(S.blen(V1), 158n, Nat.add(30n, 128n), hR1, {{==}}), hw1))
    case False{{}}:
      P3{{ip, lo, hi, bc, out, len, V1, T, hT20, e1, hw1, h1T, hln, {{==}}}}

# the distance table's entry
def LENw({ST}, -out: Array<U32>, +pos: U32, +len: U32, +V: @LB@, +T: Nat, +hTK: {isT('Nat.is_lt(T, 1n+22n)')}, +hT20: {isT('Nat.is_lt(T, 1n+20n)')}, {H1T}, +V1: @LB@, +e1: {eq('Nat.add(T, S.blen(V1))', 'S.blen(V)', 'Nat')}, +hR1: {isF('Nat.is_lt(S.blen(V1), 158n)')}, +hw1: {WF('ip', 'lo', 'hi', 'bc', 'V1')}, +g: Sigma<&2, &2, U32, e2 => Sigma<&2, &2, {eq('Array.get(U32, @F2@, lo)', '(@F2@, e2)', 'Array<U32> & U32')}, _ => Sigma<&2, &2, {isT('Lv.ok(e2)')}, _ => {isT('Lx.xl(True{}, e2)')}>>>) -> {ZT("F.fz_dent(Array.get(U32, @F2@, lo), @A@, ip, lo, hi, bc, @F1@, out, pos, len, mb)")}:
  match g:
    case (+e2, +g1):
      match g1:
        case (+qg, +g2):
          match g2:
            case (+hok2, +hxd):
              +lo2 = lo
              ZP.tr(d, rs, E, V, @F1@, @F2@, pos, F.fz_dent(Array.get(U32, @F2@, lo), @A@, ip, lo, hi, bc, @F1@, out, pos, len, mb), F.fz_dent((@F2@, e2), @A@, ip, lo, hi, bc, @F1@, out, pos, len, mb), Equal.cong(Array<U32> & U32, F.Fz, z => F.fz_dent(z, @A@, ip, lo, hi, bc, @F1@, out, pos, len, mb), Array.get(U32, @F2@, lo), (@F2@, e2), qg), DST(Bool.and(U32.is_lt(e2, 16777216), U32.is_le(({DIST} + mb : U32), pos)), {STA}, out, pos, len, e2, {DIST}, V, T, hTK, hT20, h1T, hln, V1, e1, hR1, hw1, hxd))

# after a length: a refill
def LENv(@G@, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -out: Array<U32>, +pos: U32, +len: U32, +V: @LB@, +T: Nat, +hTK: {isT('Nat.is_lt(T, 1n+22n)')}, +hT20: {isT('Nat.is_lt(T, 1n+20n)')}, {H1T}, +V1: @LB@, +e1: {eq('Nat.add(T, S.blen(V1))', 'S.blen(V)', 'Nat')}, +hR1: {isF('Nat.is_lt(S.blen(V1), 158n)')}, +r: Sigma<&2, &2, Fl.WS, v => Sigma<&2, &2, {eq('F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32))', 'F.Rf{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}', 'F.Rf')}, _ => Sigma<&2, &2, {isF('Nat.is_lt(U32.to_nat(Fl.wbc(v)), 32n)')}, _ => {WF('Fl.wip(v)', 'Fl.wlo(v)', 'Fl.whi(v)', 'Fl.wbc(v)', 'V1')}>>>) -> {ZT("F.fz_dref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, len, mb)")}:
  match r:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +hw2):
              ZP.tr(d, rs, E, V, @F1@, @F2@, pos, F.fz_dref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, len, mb), F.fz_dref(F.Rf{{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}}, @F1@, @F2@, out, pos, len, mb), Equal.cong(F.Rf, F.Fz, z => F.fz_dref(z, @F1@, @F2@, out, pos, len, mb), F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), F.Rf{{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}}, q1), LENw(@GA@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), q2, out, pos, len, V, T, hTK, hT20, h1T, hln, V1, e1, hR1, hw2, Lx.TGX(dl2, Lt2, l2, nU2, Q, hQ, ht2, True{{}}, Fl.wlo(v))))

# a length's bits (<= 22, >= 1) taken
def LENu({ST}, -out: Array<U32>, +pos: U32, +e: U32, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +hTK: {isT('Nat.is_lt(' + TLN + ', 1n+22n)')}, +hT20: {isT('Nat.is_lt(' + TLN + ', 1n+20n)')}, +h1l: {L1E}, +r: {TKR(TLN, 'ip', 'lo', 'hi', 'bc', TL)}) -> {ZT("F.fz_dref(F.refill(@A@, ip, F.fun(lo, hi, " + TL + "), U32.shrn(hi, U32.to_nat(" + TL + ")), (bc - " + TL + " : U32), U32.is_lt((bc - " + TL + " : U32), 32)), @F1@, @F2@, out, pos, " + LEN + ", mb)")}:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          +hR1 = Ffs.GEs({TLN}, S.blen(V1), S.blen(V), 22n, 158n, e1, hR, hTK)
          LENv(@GA@, ip, F.fun(lo, hi, {TL}), U32.shrn(hi, U32.to_nat({TL})), (bc - {TL} : U32), out, pos, {LEN}, V, {TLN}, hTK, hT20, ADD0(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), h1l), LNB(e, lo), V1, e1, hR1, Flc.RFX(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, 0n, {{==}}, {{==}}, Fl.WS{{ip, F.fun(lo, hi, {TL}), U32.shrn(hi, U32.to_nat({TL})), (bc - {TL} : U32)}}, V1, {GE}(S.blen(V1), 158n, 128n, hR1, {{==}}), hw1))

# the end of block's bits (<= 15, >= 1)
def EOBu({ST}, -out: Array<U32>, +pos: U32, +e: U32, +V: @LB@, +hle: {isT('Nat.is_lt(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n))')}, +h1l: {L1E}, +r: {TKR('U32.to_nat(U32.and(e, 15))', 'ip', 'lo', 'hi', 'bc', 'U32.and(e, 15)')}) -> {ZT("F.Fz{@A@, ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), @F1@, @F2@, out, pos, 1, 0}")}:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          P1{{ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), out, V1, U32.to_nat(U32.and(e, 15)), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {{==}}), e1, hw1, h1l, {{==}}}}

# a literal's bits (<= 15, >= 1)
def LITu({ST}, -out: Array<U32>, +pos: U32, +e: U32, +V: @LB@, +hle: {isT('Nat.is_lt(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n))')}, +h1l: {L1E}, +r: {TKR('U32.to_nat(U32.and(e, 15))', 'ip', 'lo', 'hi', 'bc', 'U32.and(e, 15)')}) -> {ZT("F.Fz{@A@, ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), @F1@, @F2@, F.put(out, pos, U32.shrn(e, 4n)), (pos + 1 : U32), 0, 0}")}:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          P0{{ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), F.put(out, pos, U32.shrn(e, 4n)), (pos + 1 : U32), V1, U32.to_nat(U32.and(e, 15)), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 49n, hle, {{==}}), e1, hw1, h1l, 1, {{==}}, {{==}}, {{==}}}}

# a length, the end of block, or a miss (stop 2)
def LENS(hit: Bool, eob: Bool, {ST}, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V')}, -out: Array<U32>, +pos: U32, +e: U32, +ec: {eq('U32.is_lt(e, 131072)', 'hit', 'Bool')}, +hok: {isT('Lv.ok(e)')}, +hxl: {isT('Lx.xlen(e)')}) -> {ZT("F.fz_len(hit, eob, @A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, e, mb)")}:
  match hit eob:
    case True{{}} False{{}}:
      +hle = Am.UMlt(e, 15, 4n, {{==}})
      +hxe = Am.UMlt(U32.shrn(e, 13n), 7, 3n, {{==}})
      +hT = Fz.ADDN(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hle, {{==}}), Nt.lt.le2(U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), Arr.AR.P2(3n), Arr.AR.P2(9n), hxe, {{==}}))
      +hTK : {isT('Nat.is_lt(' + TLN + ', 1n+22n)')} = Nt.add.le(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), 15n, 7n, hle, hxe)
      +hT20 : {isT('Nat.is_lt(' + TLN + ', 1n+20n)')} = Nt.add.le(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), 15n, 5n, hle, hxl)
      LENu({STA}, out, pos, e, V, hR, hTK, hT20, OKE(e, 131072, ec, {{==}}, hok), Fz.TKG(d, rs, E, ip, lo, hi, bc, {TL}, {TLN}, hT, 22n, hTK, {{==}}, hb, V, {GE}(S.blen(V), 180n, Nat.add(22n, 128n), hR, {{==}}), hw))
    case True{{}} True{{}}:
      +hle = Am.UMlt(e, 15, 4n, {{==}})
      EOBu({STA}, out, pos, e, V, hle, OKE(e, 131072, ec, {{==}}, hok), Fz.TKG(d, rs, E, ip, lo, hi, bc, U32.and(e, 15), U32.to_nat(U32.and(e, 15)), {{==}}, 15n, Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {{==}}), {{==}}, hb, V, {GE}(S.blen(V), 180n, Nat.add(15n, 128n), hR, {{==}}), hw))
    case False{{}} k:
      P2{{ip, lo, hi, bc, out, V, 0n, {{==}}, {{==}}, hw, {{==}}}}

# the literal table's entry
def SYM(c: Bool, {ST}, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V')}, -out: Array<U32>, +pos: U32, +e: U32, +ec: {eq('U32.is_lt(e, 4096)', 'c', 'Bool')}, +hok: {isT('Lv.ok(e)')}, +hxl: {isT('Lx.xlen(e)')}) -> {ZT("F.fz_sym(c, @A@, ip, lo, hi, bc, @F1@, @F2@, out, pos, e, mb)")}:
  match c:
    case True{{}}:
      +hle = Am.UMlt(e, 15, 4n, {{==}})
      LITu({STA}, out, pos, e, V, hle, OKE(e, 4096, ec, {{==}}, hok), Fz.TKG(d, rs, E, ip, lo, hi, bc, U32.and(e, 15), U32.to_nat(U32.and(e, 15)), {{==}}, 15n, Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {{==}}), {{==}}, hb, V, {GE}(S.blen(V), 180n, Nat.add(15n, 128n), hR, {{==}}), hw))
    case False{{}}:
      LENS(U32.is_lt(e, 131072), U32.is_eq(U32.shrn(e, 4n), 256), {STA}, V, hR, hw, out, pos, e, {{==}}, hok, hxl)

def FZ1b({ST}, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V')}, -out: Array<U32>, +pos: U32, +g: Sigma<&2, &2, U32, e => Sigma<&2, &2, {eq('Array.get(U32, @F1@, lo)', '(@F1@, e)', 'Array<U32> & U32')}, _ => Sigma<&2, &2, {isT('Lv.ok(e)')}, _ => {isT('Lx.xl(False{}, e)')}>>>) -> {ZT("F.fz_look(Array.get(U32, @F1@, lo), @A@, ip, lo, hi, bc, @F2@, out, pos, mb)")}:
  match g:
    case (+e, +g1):
      match g1:
        case (+qg, +g2):
          match g2:
            case (+hok, +hxl):
              ZP.tr(d, rs, E, V, @F1@, @F2@, pos, F.fz_look(Array.get(U32, @F1@, lo), @A@, ip, lo, hi, bc, @F2@, out, pos, mb), F.fz_look((@F1@, e), @A@, ip, lo, hi, bc, @F2@, out, pos, mb), Equal.cong(Array<U32> & U32, F.Fz, z => F.fz_look(z, @A@, ip, lo, hi, bc, @F2@, out, pos, mb), Array.get(U32, @F1@, lo), (@F1@, e), qg), SYM(U32.is_lt(e, 4096), {STA}, V, hR, hw, out, pos, e, {{==}}, hok, hxl))

def FZ1a(@G@, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -out: Array<U32>, +pos: U32, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +r: Sigma<&2, &2, Fl.WS, v => Sigma<&2, &2, {eq('F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32))', 'F.Rf{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}', 'F.Rf')}, _ => Sigma<&2, &2, {isF('Nat.is_lt(U32.to_nat(Fl.wbc(v)), 32n)')}, _ => {WF('Fl.wip(v)', 'Fl.wlo(v)', 'Fl.whi(v)', 'Fl.wbc(v)', 'V')}>>>) -> {ZT("F.fz_ref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, mb)")}:
  match r:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +hw2):
              ZP.tr(d, rs, E, V, @F1@, @F2@, pos, F.fz_ref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, mb), F.fz_ref(F.Rf{{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}}, @F1@, @F2@, out, pos, mb), Equal.cong(F.Rf, F.Fz, z => F.fz_ref(z, @F1@, @F2@, out, pos, mb), F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), F.Rf{{@A@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}}, q1), FZ1b(@GA@, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), q2, V, hR, hw2, out, pos, Lx.TGX(dl1, Lt1, l1, nU1, Q, hQ, ht1, False{{}}, Fl.wlo(v))))

# Exported: ffz's FZ1 with progress: one step of the loop (a refill, then a
# table entry) from a view of 180 bits or more
def FZP(@G@, +ip: U32, +lo: U32, +hi: U32, +bc: U32, -out: Array<U32>, +pos: U32, +V: @LB@, +hR: {isF('Nat.is_lt(S.blen(V), 180n)')}, +hw: {WF('ip', 'lo', 'hi', 'bc', 'V')}) -> {ZT("F.fz_ref(F.refill(@A@, ip, lo, hi, bc, U32.is_lt(bc, 32)), @F1@, @F2@, out, pos, mb)")}:
  FZ1a(@GA@, ip, lo, hi, bc, out, pos, V, hR, Flc.RFX(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, 0n, {{==}}, {{==}}, Fl.WS{{ip, lo, hi, bc}}, V, {GE}(S.blen(V), 180n, 128n, hR, {{==}}), hw))
""")
out_ = "".join(o).rstrip("\n").split("\n")
out_ = [l.replace("-out: Array<U32>", "out: Array<U32>") if l.startswith("def ") else l for l in out_]
print("\n".join(out_))
