# Liveness (S6, source_ends; xgs 21): ffz's FZ1 (one step of the fast loop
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
type ZP<-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: List<&2, Bool>, -F1: Array<U32>, -F2: Array<U32>, -pos0: U32, -x: F.Fz> is Type:
  P0{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(c, 49n) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), +h1: {Nat.is_lt(0n, c) == True{} : Bool}, +k: U32, +hk: {Nat.is_lt(U32.to_nat(k), 767n) == True{} : Bool}, +hp: {pos == (pos0 + k : U32) : U32}, he: {x == F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 0, 0} : F.Fz}}
  P1{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(c, 16n) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), +h1: {Nat.is_lt(0n, c) == True{} : Bool}, he: {x == F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos0, 1, 0} : F.Fz}}
  P2{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(c, 1n) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), he: {x == F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos0, 2, 0} : F.Fz}}
  P3{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +len: U32, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(c, 21n) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), +h1: {Nat.is_lt(0n, c) == True{} : Bool}, +hln: {Nat.is_lt(U32.to_nat(len), 767n) == True{} : Bool}, he: {x == F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos0, 3, len} : F.Fz}}

def ZP.tr(-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: List<&2, Bool>, -F1: Array<U32>, -F2: Array<U32>, -pos0: U32, -x: F.Fz, -y: F.Fz, +q: {x == y : F.Fz}, h: ZP<d, rs, E, V, F1, F2, pos0, y>) -> ZP<d, rs, E, V, F1, F2, pos0, x>:
  match h:
    case P0{+ip, +lo, +hi, +bc, out, +pos, +V2, +c, +hc, +hL, +hw, +h1, +k, +hk, +hp, he}:
      P0{ip, lo, hi, bc, out, pos, V2, c, hc, hL, hw, h1, k, hk, hp, Equal.trans(F.Fz, x, y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 0, 0}, q, he)}
    case P1{+ip, +lo, +hi, +bc, out, +V2, +c, +hc, +hL, +hw, +h1, he}:
      P1{ip, lo, hi, bc, out, V2, c, hc, hL, hw, h1, Equal.trans(F.Fz, x, y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos0, 1, 0}, q, he)}
    case P2{+ip, +lo, +hi, +bc, out, +V2, +c, +hc, +hL, +hw, he}:
      P2{ip, lo, hi, bc, out, V2, c, hc, hL, hw, Equal.trans(F.Fz, x, y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos0, 2, 0}, q, he)}
    case P3{+ip, +lo, +hi, +bc, out, +len, +V2, +c, +hc, +hL, +hw, +h1, +hln, he}:
      P3{ip, lo, hi, bc, out, len, V2, c, hc, hL, hw, h1, hln, Equal.trans(F.Fz, x, y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos0, 3, len}, q, he)}

# Numbers
# -------
# a U32 not 0 is above 0
def NZ(+v: Nat, +h: {Bool.not(Nat.is_eq(v, 0n)) == True{} : Bool}) -> {Nat.is_lt(0n, v) == True{} : Bool}:
  match v:
    case 0n:
      Nt.clash.ft({Nat.is_lt(0n, 0n) == True{} : Bool}, h)
    case 1n+(+k):
      {==}

def UNE(+a: U32, +h: {U32.is_ne(a, 0) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(a)) == True{} : Bool}:
  NZ(U32.to_nat(a), Equal.trans(Bool, Bool.not(Nat.is_eq(U32.to_nat(a), U32.to_nat(0))), U32.is_ne(a, 0), True{}, Equal.cong(Cmp, Bool, c => Bool.not(Cmp.is_eq(c)), Nat.cmp(U32.to_nat(a), U32.to_nat(0)), U32.cmp(a, 0), Arr.BP.U.cmp(a, 0)), h))

# an ok entry below M (M <= 2^31) takes bits: its low 4 bits are not 0
def OKN(c: Bool, +e: U32, +M: U32, +ec: {U32.is_eq(e, 2147483648) == c : Bool}, +hlt: {U32.is_lt(e, M) == True{} : Bool}, +hM: {U32.is_lt(2147483648, M) == False{} : Bool}, +hok: {Bool.or(c, U32.is_ne(U32.and(e, 15), 0)) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(U32.and(e, 15))) == True{} : Bool}:
  match c:
    case True{}:
      +q = Nt.ueq(e, 2147483648, ec)
      +h2 = Equal.trans(Bool, U32.is_lt(2147483648, M), U32.is_lt(e, M), True{}, Equal.cong(U32, Bool, z => U32.is_lt(z, M), 2147483648, e, Equal.sym(U32, e, 2147483648, q)), hlt)
      Nt.clash.ft({Nat.is_lt(0n, U32.to_nat(U32.and(e, 15))) == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_lt(2147483648, M), True{}, Equal.sym(Bool, U32.is_lt(2147483648, M), False{}, hM), h2))
    case False{}:
      UNE(U32.and(e, 15), hok)

def OKE(+e: U32, +M: U32, +hlt: {U32.is_lt(e, M) == True{} : Bool}, +hM: {U32.is_lt(2147483648, M) == False{} : Bool}, +hok: {Lv.ok(e) == True{} : Bool}) -> {Nat.is_lt(0n, U32.to_nat(U32.and(e, 15))) == True{} : Bool}:
  OKN(U32.is_eq(e, 2147483648), e, M, {==}, hlt, hM, hok)

# more bits after some
def ADD0(+a: Nat, +b: Nat, +h: {Nat.is_lt(0n, a) == True{} : Bool}) -> {Nat.is_lt(0n, Nat.add(a, b)) == True{} : Bool}:
  Nt.lt.le(a, 0n, Nat.add(a, b), h, Nt.le.addr(a, b))

# a length: a base <= 511 and <= 7 extra bits, below 767
def LNB(+e: U32, +lo: U32) -> {Nat.is_lt(U32.to_nat((((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(U32.and(e, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e, 13n), 7))) - 1)) : U32)), 767n) == True{} : Bool}:
  +a = U32.and(U32.shrn(e, 4n), 511)
  +x = U32.and(U32.shrn(e, 13n), 7)
  +m = U32.sub(U32.shln(1, U32.to_nat(x)), 1)
  +b = U32.and(U32.shrn(lo, U32.to_nat(U32.and(e, 15))), m)
  +hx : {Nat.is_lt(U32.to_nat(x), Arr.AR.P2(3n)) == True{} : Bool} = Am.UMlt(U32.shrn(e, 13n), 7, 3n, {==})
  +hx32 = Nt.lt.le2(U32.to_nat(x), Arr.AR.P2(3n), 32n, hx, {==})
  +hm : {U32.to_nat(m) == Arr.AR.M(U32.to_nat(x)) : Nat} = Arr.AR.msub(U32.to_nat(x), U32.shln(1, U32.to_nat(x)), Ft.pwv(U32.to_nat(x), hx32))
  +hb : {Nat.is_lt(U32.to_nat(b), Arr.AR.P2(U32.to_nat(x))) == True{} : Bool} = Am.UMlt(U32.shrn(lo, U32.to_nat(U32.and(e, 15))), m, U32.to_nat(x), hm)
  +hb8 : {Nat.is_lt(U32.to_nat(b), Arr.AR.P2(8n)) == True{} : Bool} = Arr.BP.lt.trans(U32.to_nat(b), Arr.AR.P2(U32.to_nat(x)), Arr.AR.P2(8n), hb, Arr.AR.p2.lt(U32.to_nat(x), 8n, hx))
  +hb9 : {Nat.is_lt(U32.to_nat(b), Arr.AR.P2(9n)) == True{} : Bool} = Arr.BP.lt.trans(U32.to_nat(b), Arr.AR.P2(8n), Arr.AR.P2(9n), hb8, {==})
  +ha : {Nat.is_lt(U32.to_nat(a), Arr.AR.P2(9n)) == True{} : Bool} = Am.UMlt(U32.shrn(e, 4n), 511, 9n, {==})
  +es = Fz.ADDN(a, b, ha, hb9)
  +hs : {Nat.is_lt(Nat.add(U32.to_nat(a), U32.to_nat(b)), 767n) == True{} : Bool} = Nt.lt.add2(U32.to_nat(a), Arr.AR.P2(9n), U32.to_nat(b), 255n, ha, hb8)
  Nt.lt.rw(U32.to_nat(U32.add(a, b)), Nat.add(U32.to_nat(a), U32.to_nat(b)), 767n, es, hs)

# The step
# --------
# a copy's output, whatever it is
def ZCP(cf: F.Cf, -d: Nat, +rs: List<&2, U32>, -E: Nat, -V: List<&2, Bool>, -F1: Array<U32>, -F2: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +pos: U32, +len: U32, +hln: {Nat.is_lt(U32.to_nat(len), 767n) == True{} : Bool}, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(c, 49n) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), +h1: {Nat.is_lt(0n, c) == True{} : Bool}) -> ZP<d, rs, E, V, F1, F2, pos, F.fz_copied(cf, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, (pos + len : U32))>:
  match cf:
    case F.Cf{w}:
      P0{ip, lo, hi, bc, w, (pos + len : U32), V2, c, hc, hL, hw, h1, len, hln, {==}, {==}}

# a distance's entry: its bits (<= 30)
def DSTt(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +len: U32, +e2: U32, +dist: U32, +V: List<&2, Bool>, +T: Nat, +hTK: {Nat.is_lt(T, 1n+22n) == True{} : Bool}, +hT20: {Nat.is_lt(T, 1n+20n) == True{} : Bool}, +h1T: {Nat.is_lt(0n, T) == True{} : Bool}, +hln: {Nat.is_lt(U32.to_nat(len), 767n) == True{} : Bool}, +V1: List<&2, Bool>, +e1: {Nat.add(T, S.blen(V1)) == S.blen(V) : Nat}, +T2: Nat, +hT2: {Nat.is_lt(T2, 1n+30n) == True{} : Bool}, +hT28: {Nat.is_lt(T2, 1n+28n) == True{} : Bool}, +r: Sigma<&2, &2, List<&2, Bool>, V2 => Sigma<&2, &2, {Nat.add(T2, S.blen(V2)) == S.blen(V1) : Nat}, _ => Fv.WF(Fc.cy(d, rs, E), E, ip, F.fun(lo, hi, U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15)))), (bc - U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15)) : U32), V2)>>) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_dist(True{}, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, e2, dist)>:
  match r:
    case (+V3, +r1):
      match r1:
        case (+e3, +hw3):
          +hL : {Nat.add(Nat.add(T, T2), S.blen(V3)) == S.blen(V) : Nat} = Equal.trans(Nat, Nat.add(Nat.add(T, T2), S.blen(V3)), Nat.add(T, Nat.add(T2, S.blen(V3))), S.blen(V), Fv.aas(T, T2, S.blen(V3)), Equal.trans(Nat, Nat.add(T, Nat.add(T2, S.blen(V3))), Nat.add(T, S.blen(V1)), S.blen(V), Equal.cong(Nat, Nat, z => Nat.add(T, z), Nat.add(T2, S.blen(V3)), S.blen(V1), e3), e1))
          ZCP(F.copy(Bool.and(U32.is_ge(dist, 20), U32.is_le((dist + 3 : U32), pos)), out, pos, len, dist), d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), ip, F.fun(lo, hi, U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15)))), (bc - U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15)) : U32), pos, len, hln, V3, Nat.add(T, T2), Nt.add.le(T, T2, 20n, 28n, hT20, hT28), hL, hw3, ADD0(T, T2, h1T))

def DST(hit: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +len: U32, +e2: U32, +dist: U32, +V: List<&2, Bool>, +T: Nat, +hTK: {Nat.is_lt(T, 1n+22n) == True{} : Bool}, +hT20: {Nat.is_lt(T, 1n+20n) == True{} : Bool}, +h1T: {Nat.is_lt(0n, T) == True{} : Bool}, +hln: {Nat.is_lt(U32.to_nat(len), 767n) == True{} : Bool}, +V1: List<&2, Bool>, +e1: {Nat.add(T, S.blen(V1)) == S.blen(V) : Nat}, +hR1: {Nat.is_lt(S.blen(V1), 158n) == False{} : Bool}, +hw1: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V1), +hxd: {Lx.xdst(e2) == True{} : Bool}) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_dist(hit, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, e2, dist)>:
  match hit:
    case True{}:
      +hle = Am.UMlt(e2, 15, 4n, {==})
      +hxe = Am.UMlt(U32.shrn(e2, 20n), 15, 4n, {==})
      +hT = Fz.ADDN(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15), Nt.lt.le2(U32.to_nat(U32.and(e2, 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hle, {==}), Nt.lt.le2(U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hxe, {==}))
      +hT2 : {Nat.is_lt(Nat.add(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))), 1n+30n) == True{} : Bool} = Nt.add.le(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)), 15n, 15n, hle, hxe)
      +hT28 : {Nat.is_lt(Nat.add(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))), 1n+28n) == True{} : Bool} = Nt.add.le(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)), 15n, 13n, hle, hxd)
      DSTt(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, out, pos, len, e2, dist, V, T, hTK, hT20, h1T, hln, V1, e1, Nat.add(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))), hT2, hT28, Fz.TKG(d, rs, E, ip, lo, hi, bc, U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15)), Nat.add(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))), hT, 30n, hT2, {==}, hb, V1, V6.GE.tr(S.blen(V1), 158n, Nat.add(30n, 128n), hR1, {==}), hw1))
    case False{}:
      P3{ip, lo, hi, bc, out, len, V1, T, hT20, e1, hw1, h1T, hln, {==}}

# the distance table's entry
def LENw(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +len: U32, +V: List<&2, Bool>, +T: Nat, +hTK: {Nat.is_lt(T, 1n+22n) == True{} : Bool}, +hT20: {Nat.is_lt(T, 1n+20n) == True{} : Bool}, +h1T: {Nat.is_lt(0n, T) == True{} : Bool}, +hln: {Nat.is_lt(U32.to_nat(len), 767n) == True{} : Bool}, +V1: List<&2, Bool>, +e1: {Nat.add(T, S.blen(V1)) == S.blen(V) : Nat}, +hR1: {Nat.is_lt(S.blen(V1), 158n) == False{} : Bool}, +hw1: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V1), +g: Sigma<&2, &2, U32, e2 => Sigma<&2, &2, {Array.get(U32, Fs.FA(Lt2, l2, nU2, True{}), lo) == (Fs.FA(Lt2, l2, nU2, True{}), e2) : Array<U32> & U32}, _ => Sigma<&2, &2, {Lv.ok(e2) == True{} : Bool}, _ => {Lx.xl(True{}, e2) == True{} : Bool}>>>) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_dent(Array.get(U32, Fs.FA(Lt2, l2, nU2, True{}), lo), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), out, pos, len, mb)>:
  match g:
    case (+e2, +g1):
      match g1:
        case (+qg, +g2):
          match g2:
            case (+hok2, +hxd):
              +lo2 = lo
              ZP.tr(d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_dent(Array.get(U32, Fs.FA(Lt2, l2, nU2, True{}), lo), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), out, pos, len, mb), F.fz_dent((Fs.FA(Lt2, l2, nU2, True{}), e2), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), out, pos, len, mb), Equal.cong(Array<U32> & U32, F.Fz, z => F.fz_dent(z, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), out, pos, len, mb), Array.get(U32, Fs.FA(Lt2, l2, nU2, True{}), lo), (Fs.FA(Lt2, l2, nU2, True{}), e2), qg), DST(Bool.and(U32.is_lt(e2, 16777216), U32.is_le(((((e2 >> 4n) .&. 65535) + (U32.shrn(lo2, U32.to_nat(U32.and(e2, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))) - 1)) : U32) + mb : U32), pos)), d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, out, pos, len, e2, (((e2 >> 4n) .&. 65535) + (U32.shrn(lo2, U32.to_nat(U32.and(e2, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))) - 1)) : U32), V, T, hTK, hT20, h1T, hln, V1, e1, hR1, hw1, hxd))

# after a length: a refill
def LENv(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +V: List<&2, Bool>, +T: Nat, +hTK: {Nat.is_lt(T, 1n+22n) == True{} : Bool}, +hT20: {Nat.is_lt(T, 1n+20n) == True{} : Bool}, +h1T: {Nat.is_lt(0n, T) == True{} : Bool}, +hln: {Nat.is_lt(U32.to_nat(len), 767n) == True{} : Bool}, +V1: List<&2, Bool>, +e1: {Nat.add(T, S.blen(V1)) == S.blen(V) : Nat}, +hR1: {Nat.is_lt(S.blen(V1), 158n) == False{} : Bool}, +r: Sigma<&2, &2, Fl.WS, v => Sigma<&2, &2, {F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)) == F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)} : F.Rf}, _ => Sigma<&2, &2, {Nat.is_lt(U32.to_nat(Fl.wbc(v)), 32n) == False{} : Bool}, _ => Fv.WF(Fc.cy(d, rs, E), E, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), V1)>>>) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_dref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, mb)>:
  match r:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +hw2):
              ZP.tr(d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_dref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, mb), F.fz_dref(F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, mb), Equal.cong(F.Rf, F.Fz, z => F.fz_dref(z, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, mb), F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}, q1), LENw(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), q2, out, pos, len, V, T, hTK, hT20, h1T, hln, V1, e1, hR1, hw2, Lx.TGX(dl2, Lt2, l2, nU2, Q, hQ, ht2, True{}, Fl.wlo(v))))

# a length's bits (<= 22, >= 1) taken
def LENu(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +e: U32, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +hTK: {Nat.is_lt(Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), 1n+22n) == True{} : Bool}, +hT20: {Nat.is_lt(Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), 1n+20n) == True{} : Bool}, +h1l: {Nat.is_lt(0n, U32.to_nat(U32.and(e, 15))) == True{} : Bool}, +r: Sigma<&2, &2, List<&2, Bool>, V2 => Sigma<&2, &2, {Nat.add(Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), S.blen(V2)) == S.blen(V) : Nat}, _ => Fv.WF(Fc.cy(d, rs, E), E, ip, F.fun(lo, hi, U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)))), (bc - U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)) : U32), V2)>>) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_dref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, F.fun(lo, hi, U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)))), (bc - U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)) : U32), U32.is_lt((bc - U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)) : U32), 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, (((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(U32.and(e, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e, 13n), 7))) - 1)) : U32), mb)>:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          +hR1 = Ffs.GEs(Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), S.blen(V1), S.blen(V), 22n, 158n, e1, hR, hTK)
          LENv(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, F.fun(lo, hi, U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)))), (bc - U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)) : U32), out, pos, (((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(U32.and(e, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e, 13n), 7))) - 1)) : U32), V, Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), hTK, hT20, ADD0(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), h1l), LNB(e, lo), V1, e1, hR1, Flc.RFX(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, 0n, {==}, {==}, Fl.WS{ip, F.fun(lo, hi, U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)))), (bc - U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)) : U32)}, V1, V6.GE.tr(S.blen(V1), 158n, 128n, hR1, {==}), hw1))

# the end of block's bits (<= 15, >= 1)
def EOBu(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +e: U32, +V: List<&2, Bool>, +hle: {Nat.is_lt(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n)) == True{} : Bool}, +h1l: {Nat.is_lt(0n, U32.to_nat(U32.and(e, 15))) == True{} : Bool}, +r: Sigma<&2, &2, List<&2, Bool>, V2 => Sigma<&2, &2, {Nat.add(U32.to_nat(U32.and(e, 15)), S.blen(V2)) == S.blen(V) : Nat}, _ => Fv.WF(Fc.cy(d, rs, E), E, ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), V2)>>) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 1, 0}>:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          P1{ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), out, V1, U32.to_nat(U32.and(e, 15)), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {==}), e1, hw1, h1l, {==}}

# a literal's bits (<= 15, >= 1)
def LITu(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +e: U32, +V: List<&2, Bool>, +hle: {Nat.is_lt(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n)) == True{} : Bool}, +h1l: {Nat.is_lt(0n, U32.to_nat(U32.and(e, 15))) == True{} : Bool}, +r: Sigma<&2, &2, List<&2, Bool>, V2 => Sigma<&2, &2, {Nat.add(U32.to_nat(U32.and(e, 15)), S.blen(V2)) == S.blen(V) : Nat}, _ => Fv.WF(Fc.cy(d, rs, E), E, ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), V2)>>) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.put(out, pos, U32.shrn(e, 4n)), (pos + 1 : U32), 0, 0}>:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          P0{ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), F.put(out, pos, U32.shrn(e, 4n)), (pos + 1 : U32), V1, U32.to_nat(U32.and(e, 15)), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 49n, hle, {==}), e1, hw1, h1l, 1, {==}, {==}, {==}}

# a length, the end of block, or a miss (stop 2)
def LENS(hit: Bool, eob: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V), out: Array<U32>, +pos: U32, +e: U32, +ec: {U32.is_lt(e, 131072) == hit : Bool}, +hok: {Lv.ok(e) == True{} : Bool}, +hxl: {Lx.xlen(e) == True{} : Bool}) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_len(hit, eob, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, e, mb)>:
  match hit eob:
    case True{} False{}:
      +hle = Am.UMlt(e, 15, 4n, {==})
      +hxe = Am.UMlt(U32.shrn(e, 13n), 7, 3n, {==})
      +hT = Fz.ADDN(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hle, {==}), Nt.lt.le2(U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), Arr.AR.P2(3n), Arr.AR.P2(9n), hxe, {==}))
      +hTK : {Nat.is_lt(Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), 1n+22n) == True{} : Bool} = Nt.add.le(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), 15n, 7n, hle, hxe)
      +hT20 : {Nat.is_lt(Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), 1n+20n) == True{} : Bool} = Nt.add.le(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), 15n, 5n, hle, hxl)
      LENu(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, out, pos, e, V, hR, hTK, hT20, OKE(e, 131072, ec, {==}, hok), Fz.TKG(d, rs, E, ip, lo, hi, bc, U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)), Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), hT, 22n, hTK, {==}, hb, V, V6.GE.tr(S.blen(V), 180n, Nat.add(22n, 128n), hR, {==}), hw))
    case True{} True{}:
      +hle = Am.UMlt(e, 15, 4n, {==})
      EOBu(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, out, pos, e, V, hle, OKE(e, 131072, ec, {==}, hok), Fz.TKG(d, rs, E, ip, lo, hi, bc, U32.and(e, 15), U32.to_nat(U32.and(e, 15)), {==}, 15n, Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {==}), {==}, hb, V, V6.GE.tr(S.blen(V), 180n, Nat.add(15n, 128n), hR, {==}), hw))
    case False{} k:
      P2{ip, lo, hi, bc, out, V, 0n, {==}, {==}, hw, {==}}

# the literal table's entry
def SYM(c: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V), out: Array<U32>, +pos: U32, +e: U32, +ec: {U32.is_lt(e, 4096) == c : Bool}, +hok: {Lv.ok(e) == True{} : Bool}, +hxl: {Lx.xlen(e) == True{} : Bool}) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_sym(c, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, e, mb)>:
  match c:
    case True{}:
      +hle = Am.UMlt(e, 15, 4n, {==})
      LITu(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, out, pos, e, V, hle, OKE(e, 4096, ec, {==}, hok), Fz.TKG(d, rs, E, ip, lo, hi, bc, U32.and(e, 15), U32.to_nat(U32.and(e, 15)), {==}, 15n, Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {==}), {==}, hb, V, V6.GE.tr(S.blen(V), 180n, Nat.add(15n, 128n), hR, {==}), hw))
    case False{}:
      LENS(U32.is_lt(e, 131072), U32.is_eq(U32.shrn(e, 4n), 256), d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, V, hR, hw, out, pos, e, {==}, hok, hxl)

def FZ1b(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V), out: Array<U32>, +pos: U32, +g: Sigma<&2, &2, U32, e => Sigma<&2, &2, {Array.get(U32, Fs.FA(Lt1, l1, nU1, False{}), lo) == (Fs.FA(Lt1, l1, nU1, False{}), e) : Array<U32> & U32}, _ => Sigma<&2, &2, {Lv.ok(e) == True{} : Bool}, _ => {Lx.xl(False{}, e) == True{} : Bool}>>>) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_look(Array.get(U32, Fs.FA(Lt1, l1, nU1, False{}), lo), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb)>:
  match g:
    case (+e, +g1):
      match g1:
        case (+qg, +g2):
          match g2:
            case (+hok, +hxl):
              ZP.tr(d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_look(Array.get(U32, Fs.FA(Lt1, l1, nU1, False{}), lo), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), F.fz_look((Fs.FA(Lt1, l1, nU1, False{}), e), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), Equal.cong(Array<U32> & U32, F.Fz, z => F.fz_look(z, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), Array.get(U32, Fs.FA(Lt1, l1, nU1, False{}), lo), (Fs.FA(Lt1, l1, nU1, False{}), e), qg), SYM(U32.is_lt(e, 4096), d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, V, hR, hw, out, pos, e, {==}, hok, hxl))

def FZ1a(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +r: Sigma<&2, &2, Fl.WS, v => Sigma<&2, &2, {F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)) == F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)} : F.Rf}, _ => Sigma<&2, &2, {Nat.is_lt(U32.to_nat(Fl.wbc(v)), 32n) == False{} : Bool}, _ => Fv.WF(Fc.cy(d, rs, E), E, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), V)>>>) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_ref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb)>:
  match r:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +hw2):
              ZP.tr(d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_ref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), F.fz_ref(F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), Equal.cong(F.Rf, F.Fz, z => F.fz_ref(z, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}, q1), FZ1b(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), q2, V, hR, hw2, out, pos, Lx.TGX(dl1, Lt1, l1, nU1, Q, hQ, ht1, False{}, Fl.wlo(v))))

# Exported: ffz's FZ1 with progress: one step of the loop (a refill, then a
# table entry) from a view of 180 bits or more
def FZP(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V)) -> ZP<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), pos, F.fz_ref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb)>:
  FZ1a(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, out, pos, V, hR, Flc.RFX(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, 0n, {==}, {==}, Fl.WS{ip, lo, hi, bc}, V, V6.GE.tr(S.blen(V), 180n, 128n, hR, {==}), hw))
