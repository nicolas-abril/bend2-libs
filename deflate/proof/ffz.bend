# One step of the fast loop on any bits (the far induction, S5): from a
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
type Z<-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: List<&2, Bool>, -F1: Array<U32>, -F2: Array<U32>, -x: F.Fz> is Type:
  Z0{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(c, 53n) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), he: {x == F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 0, 0} : F.Fz}}
  Z1{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(c, 16n) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), he: {x == F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 1, 0} : F.Fz}}
  Z2{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(c, 1n) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), he: {x == F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 2, 0} : F.Fz}}
  Z3{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(c, 23n) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), he: {x == F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 3, len} : F.Fz}}

def Z.tr(-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: List<&2, Bool>, -F1: Array<U32>, -F2: Array<U32>, -x: F.Fz, -y: F.Fz, +q: {x == y : F.Fz}, h: Z<d, rs, E, V, F1, F2, y>) -> Z<d, rs, E, V, F1, F2, x>:
  match h:
    case Z0{+ip, +lo, +hi, +bc, out, +pos, +V2, +c, +hc, +hL, +hw, he}:
      Z0{ip, lo, hi, bc, out, pos, V2, c, hc, hL, hw, Equal.trans(F.Fz, x, y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 0, 0}, q, he)}
    case Z1{+ip, +lo, +hi, +bc, out, +pos, +V2, +c, +hc, +hL, +hw, he}:
      Z1{ip, lo, hi, bc, out, pos, V2, c, hc, hL, hw, Equal.trans(F.Fz, x, y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 1, 0}, q, he)}
    case Z2{+ip, +lo, +hi, +bc, out, +pos, +V2, +c, +hc, +hL, +hw, he}:
      Z2{ip, lo, hi, bc, out, pos, V2, c, hc, hL, hw, Equal.trans(F.Fz, x, y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 2, 0}, q, he)}
    case Z3{+ip, +lo, +hi, +bc, out, +pos, +len, +V2, +c, +hc, +hL, +hw, he}:
      Z3{ip, lo, hi, bc, out, pos, len, V2, c, hc, hL, hw, Equal.trans(F.Fz, x, y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 3, len}, q, he)}

# Numbers
# -------
def NL0(+B: Nat) -> {Nat.is_lt(B, 0n) == False{} : Bool}:
  match B:
    case 0n:
      {==}
    case 1n+(+b):
      {==}

# B >= X and T <= X: B >= T
def NLT(+T: Nat, +X: Nat, +B: Nat, +h1: {Nat.is_lt(B, X) == False{} : Bool}, +h2: {Nat.is_lt(T, 1n+X) == True{} : Bool}) -> {Nat.is_lt(B, T) == False{} : Bool}:
  match T X B:
    case 0n X B:
      NL0(B)
    case 1n+(+t) 0n B:
      Nt.clash.lt0({Nat.is_lt(B, 1n+t) == False{} : Bool}, t, h2)
    case 1n+(+t) 1n+(+x) 0n:
      Nt.clash.ft({Nat.is_lt(0n, 1n+t) == False{} : Bool}, Equal.sym(Bool, True{}, False{}, h1))
    case 1n+(+t) 1n+(+x) 1n+(+b):
      NLT(t, x, b, h1, h2)

# two small numbers add in U32 as in Nat
def ADDN(+a: U32, +b: U32, +ha: {Nat.is_lt(U32.to_nat(a), Arr.AR.P2(9n)) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(b), Arr.AR.P2(9n)) == True{} : Bool}) -> {U32.to_nat((a + b : U32)) == Nat.add(U32.to_nat(a), U32.to_nat(b)) : Nat}:
  Arr.BP.U.add(a, b, Arr.BP.lt.trans(Nat.add(U32.to_nat(a), U32.to_nat(b)), Arr.AR.P2(10n), Arr.C4.Nat.up(32n, 1n), Nt.dbl.p2(9n, Nat.add(U32.to_nat(a), U32.to_nat(b)), Nt.addlt(U32.to_nat(a), U32.to_nat(b), Arr.AR.P2(9n), Nt.lt.succ(U32.to_nat(a), Arr.AR.P2(9n), ha), hb)), Nt.p2up(10n, 32n, {==})))

# The bits
# --------
# the first k bits of a list of k or more
def SPLa(+k: Nat, +V: List<&2, Bool>, +h: {Nat.is_lt(S.blen(V), k) == False{} : Bool}) -> {S.app(RB.pre(k, V), RB.suf(k, V)) == V : List<&2, Bool>}:
  match k V:
    case 0n V:
      {==}
    case 1n+(+j) Nil{}:
      Nt.clash.ft({S.app(RB.pre(1n+j, []), RB.suf(1n+j, [])) == [] : List<&2, Bool>}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+j) Con{+x, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{x, z}, S.app(RB.pre(j, t), RB.suf(j, t)), t, SPLa(j, t, h))

def SPLb(+k: Nat, +V: List<&2, Bool>, +h: {Nat.is_lt(S.blen(V), k) == False{} : Bool}) -> {S.blen(RB.pre(k, V)) == k : Nat}:
  match k V:
    case 0n V:
      {==}
    case 1n+(+j) Nil{}:
      Nt.clash.ft({S.blen(RB.pre(1n+j, [])) == 1n+j : Nat}, Equal.sym(Bool, True{}, False{}, h))
    case 1n+(+j) Con{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(RB.pre(j, t)), j, SPLb(j, t, h))

# a view moved along an equation
def WFT(+rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +V: List<&2, Bool>, +W: List<&2, Bool>, +e: {V == W : List<&2, Bool>}, +h: Fv.WF(rs, E, ip, lo, hi, bc, V)) -> Fv.WF(rs, E, ip, lo, hi, bc, W):
  %e : Fv.WF(rs, E, ip, lo, hi, bc, _)
  h

def TKG.b(+d: Nat, +rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +t: U32, +T: Nat, +ht: {U32.to_nat(t) == T : Nat}, +K: Nat, +hTK: {Nat.is_lt(T, 1n+K) == True{} : Bool}, +hK: {Nat.is_lt(K, 32n) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), Nat.add(K, 128n)) == False{} : Bool}, +h: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V), +s1: {S.app(RB.pre(T, V), RB.suf(T, V)) == V : List<&2, Bool>}, +s2: {S.blen(RB.pre(T, V)) == T : Nat}) -> Sigma<&2, &2, List<&2, Bool>, V2 => Sigma<&2, &2, {Nat.add(T, S.blen(V2)) == S.blen(V) : Nat}, _ => Fv.WF(Fc.cy(d, rs, E), E, ip, F.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), (bc - t : U32), V2)>>:
  +a = RB.pre(T, V)
  +V2 = RB.suf(T, V)
  +e1 : {Nat.add(T, S.blen(V2)) == S.blen(V) : Nat} = Equal.trans(Nat, Nat.add(T, S.blen(V2)), Nat.add(S.blen(a), S.blen(V2)), S.blen(V), Equal.cong(Nat, Nat, z => Nat.add(z, S.blen(V2)), T, S.blen(a), Equal.sym(Nat, S.blen(a), T, s2)), Equal.trans(Nat, Nat.add(S.blen(a), S.blen(V2)), S.blen(S.app(a, V2)), S.blen(V), Equal.sym(Nat, S.blen(S.app(a, V2)), Nat.add(S.blen(a), S.blen(V2)), RB.app.len(a, V2)), Equal.cong(List<&2, Bool>, Nat, z => S.blen(z), S.app(a, V2), V, s1)))
  +hT32 : {Nat.is_lt(T, 32n) == True{} : Bool} = Nt.le.lt(T, K, 32n, hTK, hK)
  +hTb = NLT(T, 32n, U32.to_nat(bc), hb, Nt.lt.le1(T, 32n, hT32))
  +hR2 = Ffs.GEs(T, S.blen(V2), S.blen(V), K, 128n, e1, hR, hTK)
  +hw2 = WFT(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V, S.app(a, V2), Equal.sym(List<&2, Bool>, S.app(a, V2), V, s1), h)
  (V2, (e1, Fv.TK(Fc.cy(d, rs, E), E, ip, lo, hi, bc, t, T, Nat.sub(31n, T), ht, Fs.AS(T, 31n, hT32), a, V2, s2, hTb, hR2, hw2)))

# Exported: the loop takes t (T <= K <= 31 bits) off a view of K + 128 bits or more
def TKG(+d: Nat, +rs: List<&2, U32>, +E: Nat, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +t: U32, +T: Nat, +ht: {U32.to_nat(t) == T : Nat}, +K: Nat, +hTK: {Nat.is_lt(T, 1n+K) == True{} : Bool}, +hK: {Nat.is_lt(K, 32n) == True{} : Bool}, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), Nat.add(K, 128n)) == False{} : Bool}, +h: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V)) -> Sigma<&2, &2, List<&2, Bool>, V2 => Sigma<&2, &2, {Nat.add(T, S.blen(V2)) == S.blen(V) : Nat}, _ => Fv.WF(Fc.cy(d, rs, E), E, ip, F.fun(lo, hi, t), U32.shrn(hi, U32.to_nat(t)), (bc - t : U32), V2)>>:
  +a = RB.pre(T, V)
  +V2 = RB.suf(T, V)
  +hTV = NLT(T, Nat.add(K, 128n), S.blen(V), hR, Nt.le.trans(T, K, Nat.add(K, 128n), hTK, Nt.le.addr(K, 128n)))
  TKG.b(d, rs, E, ip, lo, hi, bc, t, T, ht, K, hTK, hK, hb, V, hR, h, SPLa(T, V, hTV), SPLb(T, V, hTV))

# The tables
# ----------
# Exported: a fast table holds some entry at any index
def TG(+dl: Nat, +Lt: Arr.D.BT, +l: List<&2, Nat>, +nU: U32, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +ht: {Hb.tbv(dl, Lt, l, nU, Q) == True{} : Bool}, +dist: Bool, +b: U32) -> Sigma<&2, &2, U32, e => {Array.get(U32, Fs.FA(Lt, l, nU, dist), b) == (Fs.FA(Lt, l, nU, dist), e) : Array<U32> & U32}>:
  +td = Arr.BP.and.l(Nat.is_lt(dl, 32n), Bool.and(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))))), ht)
  +tp = Arr.BP.and.l(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))))), Arr.BP.and.r(Nat.is_lt(dl, 32n), Bool.and(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))))), ht))
  +tm = Arr.BP.and.l(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))), Arr.BP.and.r(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))))), Arr.BP.and.r(Nat.is_lt(dl, 32n), Bool.and(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))))), ht)))
  +tdl = Arr.BP.and.l(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))), Arr.BP.and.r(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))), Arr.BP.and.r(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))))), Arr.BP.and.r(Nat.is_lt(dl, 32n), Bool.and(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))))), ht))))
  +t9 = Arr.BP.and.l(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)), Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))), Arr.BP.and.r(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))), Arr.BP.and.r(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))))), Arr.BP.and.r(Nat.is_lt(dl, 32n), Bool.and(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))))), ht)))))
  +tn0 = Arr.BP.and.l(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q), Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)), Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))), Arr.BP.and.r(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))), Arr.BP.and.r(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))))), Arr.BP.and.r(Nat.is_lt(dl, 32n), Bool.and(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))))), ht))))))
  +tv = Arr.BP.and.r(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q), Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)), Arr.BP.and.r(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))), Arr.BP.and.r(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))), Arr.BP.and.r(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q))))), Arr.BP.and.r(Nat.is_lt(dl, 32n), Bool.and(Arr.AR.perf(dl, Lt), Bool.and(K.mirr(dl, Lt, l, 0n), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(dl)), Bool.and(Nat.is_lt(S.lenl(l), 1n+Arr.AR.P2(9n)), Bool.and(Nat.is_eq(U32.to_nat(nU), S.lenl(l)), S.hvalid(l, Q)))))), ht))))))
  +tn = Pk.eq.true(U32.to_nat(nU), S.lenl(l), tn0)
+kd = D.tk_of(dist, nU)
+e : {Fs.FA(Lt, l, nU, dist) == Arr.AR.toArr(Ft.FTt(kd, l, dl, Lt)) : Array<U32>} = Ft.FT.eq(kd, dl, td, Lt, tp, l, tm, tdl, nU, tn)
+hp : {Arr.AR.perf(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt)) == True{} : Bool} = Hr.fl.perf(kd, S.lenl(l), 0n, l, dl, Lt, En.NXT(l), Ft.Ct(Ft.Rt(kd), D.tk_miss(kd)), 0, Ft.Ct.perf(Ft.Rt(kd), D.tk_miss(kd)))
+hr : {Nat.is_lt(Ft.Rt(kd), 32n) == True{} : Bool} = Nt.lt.le2(Ft.Rt(kd), 15n, 32n, Ft.rt15(kd), {==})
(Arr.AR.A.at(Ft.Rt(kd), Ft.FTt(kd, l, dl, Lt), U32.to_nat(U32.and(b, U32.sub(Arr.AR.A.pow(Ft.Rt(kd)), 1)))), Am.GET(Ft.Rt(kd), Fs.FA(Lt, l, nU, dist), Ft.FTt(kd, l, dl, Lt), e, hp, hr, b))

# a copy's output, whatever it is
def ZCP(cf: F.Cf, -d: Nat, +rs: List<&2, U32>, -E: Nat, -V: List<&2, Bool>, -F1: Array<U32>, -F2: Array<U32>, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +pos: U32, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(c, 53n) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2)) -> Z<d, rs, E, V, F1, F2, F.fz_copied(cf, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, pos)>:
  match cf:
    case F.Cf{w}:
      Z0{ip, lo, hi, bc, w, pos, V2, c, hc, hL, hw, {==}}

# a distance's entry: its bits (<= 30), or stop 3
def DSTt(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +len: U32, +e2: U32, +dist: U32, +V: List<&2, Bool>, +T: Nat, +hTK: {Nat.is_lt(T, 1n+22n) == True{} : Bool}, +V1: List<&2, Bool>, +e1: {Nat.add(T, S.blen(V1)) == S.blen(V) : Nat}, +T2: Nat, +hT2: {Nat.is_lt(T2, 1n+30n) == True{} : Bool}, +r: Sigma<&2, &2, List<&2, Bool>, V2 => Sigma<&2, &2, {Nat.add(T2, S.blen(V2)) == S.blen(V1) : Nat}, _ => Fv.WF(Fc.cy(d, rs, E), E, ip, F.fun(lo, hi, U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15)))), (bc - U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15)) : U32), V2)>>) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_dist(True{}, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, e2, dist)>:
  match r:
    case (+V3, +r1):
      match r1:
        case (+e3, +hw3):
          +hL : {Nat.add(Nat.add(T, T2), S.blen(V3)) == S.blen(V) : Nat} = Equal.trans(Nat, Nat.add(Nat.add(T, T2), S.blen(V3)), Nat.add(T, Nat.add(T2, S.blen(V3))), S.blen(V), Fv.aas(T, T2, S.blen(V3)), Equal.trans(Nat, Nat.add(T, Nat.add(T2, S.blen(V3))), Nat.add(T, S.blen(V1)), S.blen(V), Equal.cong(Nat, Nat, z => Nat.add(T, z), Nat.add(T2, S.blen(V3)), S.blen(V1), e3), e1))
          ZCP(F.copy(Bool.and(U32.is_ge(dist, 20), U32.is_le((dist + 3 : U32), pos)), out, pos, len, dist), d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), ip, F.fun(lo, hi, U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15)))), (bc - U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15)) : U32), (pos + len : U32), V3, Nat.add(T, T2), Nt.add.le(T, T2, 22n, 30n, hTK, hT2), hL, hw3)

def DST(hit: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +len: U32, +e2: U32, +dist: U32, +V: List<&2, Bool>, +T: Nat, +hTK: {Nat.is_lt(T, 1n+22n) == True{} : Bool}, +V1: List<&2, Bool>, +e1: {Nat.add(T, S.blen(V1)) == S.blen(V) : Nat}, +hR1: {Nat.is_lt(S.blen(V1), 158n) == False{} : Bool}, +hw1: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V1)) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_dist(hit, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, e2, dist)>:
  match hit:
    case True{}:
      +hle = Am.UMlt(e2, 15, 4n, {==})
      +hxe = Am.UMlt(U32.shrn(e2, 20n), 15, 4n, {==})
      +hT = ADDN(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15), Nt.lt.le2(U32.to_nat(U32.and(e2, 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hle, {==}), Nt.lt.le2(U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hxe, {==}))
      +hT2 : {Nat.is_lt(Nat.add(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))), 1n+30n) == True{} : Bool} = Nt.add.le(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15)), 15n, 15n, hle, hxe)
      DSTt(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, out, pos, len, e2, dist, V, T, hTK, V1, e1, Nat.add(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))), hT2, TKG(d, rs, E, ip, lo, hi, bc, U32.add(U32.and(e2, 15), U32.and(U32.shrn(e2, 20n), 15)), Nat.add(U32.to_nat(U32.and(e2, 15)), U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))), hT, 30n, hT2, {==}, hb, V1, V6.GE.tr(S.blen(V1), 158n, Nat.add(30n, 128n), hR1, {==}), hw1))
    case False{}:
      Z3{ip, lo, hi, bc, out, pos, len, V1, T, hTK, e1, hw1, {==}}

# the distance table's entry
def LENw(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +len: U32, +V: List<&2, Bool>, +T: Nat, +hTK: {Nat.is_lt(T, 1n+22n) == True{} : Bool}, +V1: List<&2, Bool>, +e1: {Nat.add(T, S.blen(V1)) == S.blen(V) : Nat}, +hR1: {Nat.is_lt(S.blen(V1), 158n) == False{} : Bool}, +hw1: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V1), +g: Sigma<&2, &2, U32, e2 => {Array.get(U32, Fs.FA(Lt2, l2, nU2, True{}), lo) == (Fs.FA(Lt2, l2, nU2, True{}), e2) : Array<U32> & U32}>) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_dent(Array.get(U32, Fs.FA(Lt2, l2, nU2, True{}), lo), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), out, pos, len, mb)>:
  match g:
    case (+e2, +qg):
      +lo2 = lo
      Z.tr(d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_dent(Array.get(U32, Fs.FA(Lt2, l2, nU2, True{}), lo), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), out, pos, len, mb), F.fz_dent((Fs.FA(Lt2, l2, nU2, True{}), e2), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), out, pos, len, mb), Equal.cong(Array<U32> & U32, F.Fz, z => F.fz_dent(z, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), out, pos, len, mb), Array.get(U32, Fs.FA(Lt2, l2, nU2, True{}), lo), (Fs.FA(Lt2, l2, nU2, True{}), e2), qg), DST(Bool.and(U32.is_lt(e2, 16777216), U32.is_le(((((e2 >> 4n) .&. 65535) + (U32.shrn(lo2, U32.to_nat(U32.and(e2, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))) - 1)) : U32) + mb : U32), pos)), d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, out, pos, len, e2, (((e2 >> 4n) .&. 65535) + (U32.shrn(lo2, U32.to_nat(U32.and(e2, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e2, 20n), 15))) - 1)) : U32), V, T, hTK, V1, e1, hR1, hw1))

# after a length: a refill
def LENv(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +V: List<&2, Bool>, +T: Nat, +hTK: {Nat.is_lt(T, 1n+22n) == True{} : Bool}, +V1: List<&2, Bool>, +e1: {Nat.add(T, S.blen(V1)) == S.blen(V) : Nat}, +hR1: {Nat.is_lt(S.blen(V1), 158n) == False{} : Bool}, +r: Sigma<&2, &2, Fl.WS, v => Sigma<&2, &2, {F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)) == F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)} : F.Rf}, _ => Sigma<&2, &2, {Nat.is_lt(U32.to_nat(Fl.wbc(v)), 32n) == False{} : Bool}, _ => Fv.WF(Fc.cy(d, rs, E), E, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), V1)>>>) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_dref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, mb)>:
  match r:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +hw2):
              Z.tr(d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_dref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, mb), F.fz_dref(F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, mb), Equal.cong(F.Rf, F.Fz, z => F.fz_dref(z, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, len, mb), F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}, q1), LENw(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), q2, out, pos, len, V, T, hTK, V1, e1, hR1, hw2, TG(dl2, Lt2, l2, nU2, Q, hQ, ht2, True{}, Fl.wlo(v))))

# a length's bits (<= 22) taken
def LENu(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +e: U32, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +hTK: {Nat.is_lt(Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), 1n+22n) == True{} : Bool}, +r: Sigma<&2, &2, List<&2, Bool>, V2 => Sigma<&2, &2, {Nat.add(Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), S.blen(V2)) == S.blen(V) : Nat}, _ => Fv.WF(Fc.cy(d, rs, E), E, ip, F.fun(lo, hi, U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)))), (bc - U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)) : U32), V2)>>) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_dref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, F.fun(lo, hi, U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)))), (bc - U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)) : U32), U32.is_lt((bc - U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)) : U32), 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, (((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(U32.and(e, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e, 13n), 7))) - 1)) : U32), mb)>:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          +hR1 = Ffs.GEs(Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), S.blen(V1), S.blen(V), 22n, 158n, e1, hR, hTK)
          LENv(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, F.fun(lo, hi, U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)))), (bc - U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)) : U32), out, pos, (((e >> 4n) .&. 511) + (U32.shrn(lo, U32.to_nat(U32.and(e, 15))) .&. (U32.shln(1, U32.to_nat(U32.and(U32.shrn(e, 13n), 7))) - 1)) : U32), V, Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), hTK, V1, e1, hR1, Flc.RFX(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, 0n, {==}, {==}, Fl.WS{ip, F.fun(lo, hi, U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7))), U32.shrn(hi, U32.to_nat(U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)))), (bc - U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)) : U32)}, V1, V6.GE.tr(S.blen(V1), 158n, 128n, hR1, {==}), hw1))

# the end of block's bits (<= 15)
def EOBu(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +e: U32, +V: List<&2, Bool>, +hle: {Nat.is_lt(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n)) == True{} : Bool}, +r: Sigma<&2, &2, List<&2, Bool>, V2 => Sigma<&2, &2, {Nat.add(U32.to_nat(U32.and(e, 15)), S.blen(V2)) == S.blen(V) : Nat}, _ => Fv.WF(Fc.cy(d, rs, E), E, ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), V2)>>) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 1, 0}>:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          Z1{ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), out, pos, V1, U32.to_nat(U32.and(e, 15)), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {==}), e1, hw1, {==}}

# a literal's bits (<= 15)
def LITu(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, out: Array<U32>, +pos: U32, +e: U32, +V: List<&2, Bool>, +hle: {Nat.is_lt(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n)) == True{} : Bool}, +r: Sigma<&2, &2, List<&2, Bool>, V2 => Sigma<&2, &2, {Nat.add(U32.to_nat(U32.and(e, 15)), S.blen(V2)) == S.blen(V) : Nat}, _ => Fv.WF(Fc.cy(d, rs, E), E, ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), V2)>>) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.put(out, pos, U32.shrn(e, 4n)), (pos + 1 : U32), 0, 0}>:
  match r:
    case (+V1, +r1):
      match r1:
        case (+e1, +hw1):
          Z0{ip, F.fun(lo, hi, U32.and(e, 15)), U32.shrn(hi, U32.to_nat(U32.and(e, 15))), (bc - U32.and(e, 15) : U32), F.put(out, pos, U32.shrn(e, 4n)), (pos + 1 : U32), V1, U32.to_nat(U32.and(e, 15)), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 53n, hle, {==}), e1, hw1, {==}}

# a length, the end of block, or a miss (stop 2)
def LENS(hit: Bool, eob: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V), out: Array<U32>, +pos: U32, +e: U32) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_len(hit, eob, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, e, mb)>:
  match hit eob:
    case True{} False{}:
      +hle = Am.UMlt(e, 15, 4n, {==})
      +hxe = Am.UMlt(U32.shrn(e, 13n), 7, 3n, {==})
      +hT = ADDN(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7), Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), Arr.AR.P2(9n), hle, {==}), Nt.lt.le2(U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), Arr.AR.P2(3n), Arr.AR.P2(9n), hxe, {==}))
      +hTK : {Nat.is_lt(Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), 1n+22n) == True{} : Bool} = Nt.add.le(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7)), 15n, 7n, hle, hxe)
      LENu(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, out, pos, e, V, hR, hTK, TKG(d, rs, E, ip, lo, hi, bc, U32.add(U32.and(e, 15), U32.and(U32.shrn(e, 13n), 7)), Nat.add(U32.to_nat(U32.and(e, 15)), U32.to_nat(U32.and(U32.shrn(e, 13n), 7))), hT, 22n, hTK, {==}, hb, V, V6.GE.tr(S.blen(V), 180n, Nat.add(22n, 128n), hR, {==}), hw))
    case True{} True{}:
      +hle = Am.UMlt(e, 15, 4n, {==})
      EOBu(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, out, pos, e, V, hle, TKG(d, rs, E, ip, lo, hi, bc, U32.and(e, 15), U32.to_nat(U32.and(e, 15)), {==}, 15n, Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {==}), {==}, hb, V, V6.GE.tr(S.blen(V), 180n, Nat.add(15n, 128n), hR, {==}), hw))
    case False{} k:
      Z2{ip, lo, hi, bc, out, pos, V, 0n, {==}, {==}, hw, {==}}

# the literal table's entry
def SYM(c: Bool, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V), out: Array<U32>, +pos: U32, +e: U32) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_sym(c, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, e, mb)>:
  match c:
    case True{}:
      +hle = Am.UMlt(e, 15, 4n, {==})
      LITu(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, out, pos, e, V, hle, TKG(d, rs, E, ip, lo, hi, bc, U32.and(e, 15), U32.to_nat(U32.and(e, 15)), {==}, 15n, Nt.lt.le2(U32.to_nat(U32.and(e, 15)), Arr.AR.P2(4n), 16n, hle, {==}), {==}, hb, V, V6.GE.tr(S.blen(V), 180n, Nat.add(15n, 128n), hR, {==}), hw))
    case False{}:
      LENS(U32.is_lt(e, 131072), U32.is_eq(U32.shrn(e, 4n), 256), d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, V, hR, hw, out, pos, e)

def FZ1b(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, +hb: {Nat.is_lt(U32.to_nat(bc), 32n) == False{} : Bool}, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V), out: Array<U32>, +pos: U32, +g: Sigma<&2, &2, U32, e => {Array.get(U32, Fs.FA(Lt1, l1, nU1, False{}), lo) == (Fs.FA(Lt1, l1, nU1, False{}), e) : Array<U32> & U32}>) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_look(Array.get(U32, Fs.FA(Lt1, l1, nU1, False{}), lo), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb)>:
  match g:
    case (+e, +qg):
      Z.tr(d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_look(Array.get(U32, Fs.FA(Lt1, l1, nU1, False{}), lo), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), F.fz_look((Fs.FA(Lt1, l1, nU1, False{}), e), Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), Equal.cong(Array<U32> & U32, F.Fz, z => F.fz_look(z, Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), Array.get(U32, Fs.FA(Lt1, l1, nU1, False{}), lo), (Fs.FA(Lt1, l1, nU1, False{}), e), qg), SYM(U32.is_lt(e, 4096), d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, hb, V, hR, hw, out, pos, e))

def FZ1a(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +r: Sigma<&2, &2, Fl.WS, v => Sigma<&2, &2, {F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)) == F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)} : F.Rf}, _ => Sigma<&2, &2, {Nat.is_lt(U32.to_nat(Fl.wbc(v)), 32n) == False{} : Bool}, _ => Fv.WF(Fc.cy(d, rs, E), E, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), V)>>>) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_ref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb)>:
  match r:
    case (+v, +r1):
      match r1:
        case (+q1, +r2):
          match r2:
            case (+q2, +hw2):
              Z.tr(d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_ref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), F.fz_ref(F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), Equal.cong(F.Rf, F.Fz, z => F.fz_ref(z, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), F.Rf{Arr.AR.toArr(Pk.packr(d, rs)), Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v)}, q1), FZ1b(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, Fl.wip(v), Fl.wlo(v), Fl.whi(v), Fl.wbc(v), q2, V, hR, hw2, out, pos, TG(dl1, Lt1, l1, nU1, Q, hQ, ht1, False{}, Fl.wlo(v))))

# Exported: one step of the loop (a refill, then a table entry) from a view of 180 bits or more
def FZ1(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), 180n) == False{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V)) -> Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), F.fz_ref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb)>:
  FZ1a(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, out, pos, V, hR, Flc.RFX(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, 0n, {==}, {==}, Fl.WS{ip, lo, hi, bc}, V, V6.GE.tr(S.blen(V), 180n, 128n, hR, {==}), hw))

# 52 bits a step
def N52(k: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+(+j):
      Nat.add(52n, N52(j))

# the loop's result: a state of stop 0 (no fuel left), 1, 2 or 3, its view
# c bits less, c + 52 left <= K
type ZW<-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: List<&2, Bool>, -F1: Array<U32>, -F2: Array<U32>, -K: Nat, -x: F.Fe> is Type:
  W0{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(Nat.add(c, N52(0n)), 1n+K) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), he: {x == F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 0, len}, 0n} : F.Fe}}
  W1{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +left: Nat, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(Nat.add(c, N52(left)), 1n+K) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), he: {x == F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 1, len}, left} : F.Fe}}
  W2{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +left: Nat, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(Nat.add(c, N52(left)), 1n+K) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), he: {x == F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 2, len}, left} : F.Fe}}
  W3{+ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +left: Nat, +V2: List<&2, Bool>, +c: Nat, +hc: {Nat.is_lt(Nat.add(c, N52(left)), 1n+K) == True{} : Bool}, +hL: {Nat.add(c, S.blen(V2)) == S.blen(V) : Nat}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V2), he: {x == F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 3, len}, left} : F.Fe}}

def ZW.tr(-d: Nat, -rs: List<&2, U32>, -E: Nat, -V: List<&2, Bool>, -F1: Array<U32>, -F2: Array<U32>, -K: Nat, -x: F.Fe, -y: F.Fe, +q: {x == y : F.Fe}, h: ZW<d, rs, E, V, F1, F2, K, y>) -> ZW<d, rs, E, V, F1, F2, K, x>:
  match h:
    case W0{+ip, +lo, +hi, +bc, out, +pos, +len, +V2, +c, +hc, +hL, +hw, he}:
      W0{ip, lo, hi, bc, out, pos, len, V2, c, hc, hL, hw, Equal.trans(F.Fe, x, y, F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 0, len}, 0n}, q, he)}
    case W1{+ip, +lo, +hi, +bc, out, +pos, +len, +left, +V2, +c, +hc, +hL, +hw, he}:
      W1{ip, lo, hi, bc, out, pos, len, left, V2, c, hc, hL, hw, Equal.trans(F.Fe, x, y, F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 1, len}, left}, q, he)}
    case W2{+ip, +lo, +hi, +bc, out, +pos, +len, +left, +V2, +c, +hc, +hL, +hw, he}:
      W2{ip, lo, hi, bc, out, pos, len, left, V2, c, hc, hL, hw, Equal.trans(F.Fe, x, y, F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 2, len}, left}, q, he)}
    case W3{+ip, +lo, +hi, +bc, out, +pos, +len, +left, +V2, +c, +hc, +hL, +hw, he}:
      W3{ip, lo, hi, bc, out, pos, len, left, V2, c, hc, hL, hw, Equal.trans(F.Fe, x, y, F.Fe{F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, F1, F2, out, pos, 3, len}, left}, q, he)}

# the bits so far and a step's (<= 52) within the bound
def ADB(+ca: Nat, +c1: Nat, +X: Nat, +K: Nat, +hc1: {Nat.is_lt(c1, 53n) == True{} : Bool}, +hK: {Nat.is_lt(Nat.add(ca, Nat.add(52n, N52(X))), 1n+K) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(ca, c1), N52(X)), 1n+K) == True{} : Bool}:
  +h1 : {Nat.is_lt(Nat.add(ca, Nat.add(c1, N52(X))), 1n+Nat.add(ca, Nat.add(52n, N52(X)))) == True{} : Bool} = Nt.add.le(ca, Nat.add(c1, N52(X)), ca, Nat.add(52n, N52(X)), Nt.le.refl(ca), Nt.add.le(c1, N52(X), 52n, N52(X), hc1, Nt.le.refl(N52(X))))
  Nt.le.rw(Nat.add(Nat.add(ca, c1), N52(X)), Nat.add(ca, Nat.add(c1, N52(X))), K, Fv.aas(ca, c1, N52(X)), Nt.le.trans(Nat.add(ca, Nat.add(c1, N52(X))), Nat.add(ca, Nat.add(52n, N52(X))), K, h1, hK))

# lengths so far
def ADL(+ca: Nat, +c1: Nat, +V: List<&2, Bool>, +V2: List<&2, Bool>, +V0: List<&2, Bool>, +hA: {Nat.add(ca, S.blen(V)) == S.blen(V0) : Nat}, +hL: {Nat.add(c1, S.blen(V2)) == S.blen(V) : Nat}) -> {Nat.add(Nat.add(ca, c1), S.blen(V2)) == S.blen(V0) : Nat}:
  Equal.trans(Nat, Nat.add(Nat.add(ca, c1), S.blen(V2)), Nat.add(ca, Nat.add(c1, S.blen(V2))), S.blen(V0), Fv.aas(ca, c1, S.blen(V2)), Equal.trans(Nat, Nat.add(ca, Nat.add(c1, S.blen(V2))), Nat.add(ca, S.blen(V)), S.blen(V0), Equal.cong(Nat, Nat, z => Nat.add(ca, z), Nat.add(c1, S.blen(V2)), S.blen(V), hL), hA))

# the loop from a step's result z (ca bits taken before it), p fuel left
def FZR(+p: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +K: Nat, +V0: List<&2, Bool>, +hR0: {Nat.is_lt(S.blen(V0), Nat.add(K, 180n)) == False{} : Bool}, +ca: Nat, +V: List<&2, Bool>, +hA: {Nat.add(ca, S.blen(V)) == S.blen(V0) : Nat}, +hK: {Nat.is_lt(Nat.add(ca, Nat.add(52n, N52(p))), 1n+K) == True{} : Bool}, -y: F.Fz, z: Z<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), y>) -> ZW<d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, F.fz_loop(p, y, mb)>:
  match p z:
    case 0n Z0{+ip, +lo, +hi, +bc, out, +pos, +V2, +c1, +hc1, +hL1, +hw1, he}:
      ZW.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, F.fz_loop(0n, y, mb), F.fz_loop(0n, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 0, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(0n, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 0, 0}, he), W0{ip, lo, hi, bc, out, pos, 0, V2, Nat.add(ca, c1), ADB(ca, c1, 0n, K, hc1, hK), ADL(ca, c1, V, V2, V0, hA, hL1), hw1, {==}})
    case 1n+(+q) Z0{+ip, +lo, +hi, +bc, out, +pos, +V2, +c1, +hc1, +hL1, +hw1, he}:
      +hB = ADB(ca, c1, 1n+q, K, hc1, hK)
      +hL2 = ADL(ca, c1, V, V2, V0, hA, hL1)
      +hR2 = Ffs.GEs(Nat.add(ca, c1), S.blen(V2), S.blen(V0), K, 180n, hL2, hR0, Nt.le.trans(Nat.add(ca, c1), Nat.add(Nat.add(ca, c1), N52(1n+q)), K, Nt.le.addr(Nat.add(ca, c1), N52(1n+q)), hB))
      ZW.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, F.fz_loop(1n+q, y, mb), F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 0, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(1n+q, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 0, 0}, he), FZR(q, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, K, V0, hR0, Nat.add(ca, c1), V2, hL2, hB, F.fz_ref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), FZ1(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, out, pos, V2, hR2, hw1)))
    case 0n Z1{+ip, +lo, +hi, +bc, out, +pos, +V2, +c1, +hc1, +hL1, +hw1, he}:
      ZW.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, F.fz_loop(0n, y, mb), F.fz_loop(0n, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 1, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(0n, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 1, 0}, he), W1{ip, lo, hi, bc, out, pos, 0, 0n, V2, Nat.add(ca, c1), ADB(ca, c1, 0n, K, Nt.lt.le2(c1, 16n, 53n, hc1, {==}), hK), ADL(ca, c1, V, V2, V0, hA, hL1), hw1, {==}})
    case 1n+(+q) Z1{+ip, +lo, +hi, +bc, out, +pos, +V2, +c1, +hc1, +hL1, +hw1, he}:
      ZW.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, F.fz_loop(1n+q, y, mb), F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 1, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(1n+q, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 1, 0}, he), W1{ip, lo, hi, bc, out, pos, 0, 1n+q, V2, Nat.add(ca, c1), ADB(ca, c1, 1n+q, K, Nt.lt.le2(c1, 16n, 53n, hc1, {==}), hK), ADL(ca, c1, V, V2, V0, hA, hL1), hw1, {==}})
    case 0n Z2{+ip, +lo, +hi, +bc, out, +pos, +V2, +c1, +hc1, +hL1, +hw1, he}:
      ZW.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, F.fz_loop(0n, y, mb), F.fz_loop(0n, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 2, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(0n, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 2, 0}, he), W2{ip, lo, hi, bc, out, pos, 0, 0n, V2, Nat.add(ca, c1), ADB(ca, c1, 0n, K, Nt.lt.le2(c1, 1n, 53n, hc1, {==}), hK), ADL(ca, c1, V, V2, V0, hA, hL1), hw1, {==}})
    case 1n+(+q) Z2{+ip, +lo, +hi, +bc, out, +pos, +V2, +c1, +hc1, +hL1, +hw1, he}:
      ZW.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, F.fz_loop(1n+q, y, mb), F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 2, 0}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(1n+q, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 2, 0}, he), W2{ip, lo, hi, bc, out, pos, 0, 1n+q, V2, Nat.add(ca, c1), ADB(ca, c1, 1n+q, K, Nt.lt.le2(c1, 1n, 53n, hc1, {==}), hK), ADL(ca, c1, V, V2, V0, hA, hL1), hw1, {==}})
    case 0n Z3{+ip, +lo, +hi, +bc, out, +pos, +len, +V2, +c1, +hc1, +hL1, +hw1, he}:
      ZW.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, F.fz_loop(0n, y, mb), F.fz_loop(0n, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 3, len}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(0n, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 3, len}, he), W3{ip, lo, hi, bc, out, pos, len, 0n, V2, Nat.add(ca, c1), ADB(ca, c1, 0n, K, Nt.lt.le2(c1, 23n, 53n, hc1, {==}), hK), ADL(ca, c1, V, V2, V0, hA, hL1), hw1, {==}})
    case 1n+(+q) Z3{+ip, +lo, +hi, +bc, out, +pos, +len, +V2, +c1, +hc1, +hL1, +hw1, he}:
      ZW.tr(d, rs, E, V0, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), K, F.fz_loop(1n+q, y, mb), F.fz_loop(1n+q, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 3, len}, mb), Equal.cong(F.Fz, F.Fe, w => F.fz_loop(1n+q, w, mb), y, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 3, len}, he), W3{ip, lo, hi, bc, out, pos, len, 1n+q, V2, Nat.add(ca, c1), ADB(ca, c1, 1n+q, K, Nt.lt.le2(c1, 23n, 53n, hc1, {==}), hK), ADL(ca, c1, V, V2, V0, hA, hL1), hw1, {==}})

# Exported: the loop with p fuel from a stop-0 state of view V, |V| >= 52 p + 180
def FZW(+p: Nat, +d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +rs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(rs), Lk.Bd(d)) == True{} : Bool}, +n: U32, +hn: {U32.to_nat(n) == Pk.lenn(rs) : Nat}, +dE: Nat, +hdE: {Nat.is_lt(2n+dE, 32n) == True{} : Bool}, +E: Nat, +hEd: {Nat.is_lt(E, Lk.Bd(dE)) == True{} : Bool}, +Q: Nat, +hQ: {S.p2(15n) == Q : Nat}, +dl1: Nat, +Lt1: Arr.D.BT, +l1: List<&2, Nat>, +nU1: U32, +ht1: {Hb.tbv(dl1, Lt1, l1, nU1, Q) == True{} : Bool}, +dl2: Nat, +Lt2: Arr.D.BT, +l2: List<&2, Nat>, +nU2: U32, +ht2: {Hb.tbv(dl2, Lt2, l2, nU2, Q) == True{} : Bool}, +mb: U32, +ip: U32, +lo: U32, +hi: U32, +bc: U32, out: Array<U32>, +pos: U32, +len: U32, +V: List<&2, Bool>, +hR: {Nat.is_lt(S.blen(V), Nat.add(N52(p), 180n)) == False{} : Bool}, +hw: Fv.WF(Fc.cy(d, rs, E), E, ip, lo, hi, bc, V)) -> ZW<d, rs, E, V, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), N52(p), F.fz_loop(p, F.Fz{Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, 0, len}, mb)>:
  match p:
    case 0n:
      W0{ip, lo, hi, bc, out, pos, len, V, 0n, {==}, {==}, hw, {==}}
    case 1n+(+q):
      +h180 = V6.GE.tr(S.blen(V), Nat.add(N52(1n+q), 180n), 180n, hR, Nt.le.nlt(180n, Nat.add(N52(1n+q), 180n), Nt.le.addl(N52(1n+q), 180n)))
      FZR(q, d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, N52(1n+q), V, hR, 0n, V, {==}, Nt.le.refl(N52(1n+q)), F.fz_ref(F.refill(Arr.AR.toArr(Pk.packr(d, rs)), ip, lo, hi, bc, U32.is_lt(bc, 32)), Fs.FA(Lt1, l1, nU1, False{}), Fs.FA(Lt2, l2, nU2, True{}), out, pos, mb), FZ1(d, hd, h2, rs, hl, n, hn, dE, hdE, E, hEd, Q, hQ, dl1, Lt1, l1, nU1, ht1, dl2, Lt2, l2, nU2, ht2, mb, ip, lo, hi, bc, out, pos, V, h180, hw))
