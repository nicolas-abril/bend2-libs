# Huffman layer, arrays: the lengths array mirrors a list, and cnt_loop
# counts it (shared by the encoder's tb_of and the decoder's huf_build).
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hmath.bend as H
import ../deflate.bend as D
import ../../proof-kit/packed.bend as Pk

# Helpers
# -------

def eqt(+a: Nat, +b: Nat, +h: {Nat.is_eq(a, b) == True{} : Bool}) -> {a == b : Nat}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      Arr.C1.Bool.clash.ft({0n == 1n+y : Nat}, h)
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.ft({1n+x == 0n : Nat}, h)
    case 1n+(+x) 1n+(+y):
      Equal.cong(Nat, Nat, z => 1n+z, x, y, eqt(x, y, h))

# 2^d below 2^k as the U32 bound up(k, 1) (k stays symbolic here)
def p2.up(+d: Nat, +k: Nat, +h: {Nat.is_lt(d, k) == True{} : Bool}) -> {Nat.is_lt(Arr.AR.P2(d), Arr.C4.Nat.up(k, 1n)) == True{} : Bool}:
  Arr.AR.p2.lt(d, k, h)

# i + 1, for i below 2^d
def inc(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +i: U32, +k: Nat, +hk: {U32.to_nat(i) == k : Nat}, +hb: {Nat.is_lt(k, Arr.AR.P2(d)) == True{} : Bool}) -> {U32.to_nat((i + 1 : U32)) == 1n+k : Nat}:
  +h1 = H.lt.le.trans(1n+k, 1n+Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), hb, H.lt.le(Arr.AR.P2(d), Arr.C4.Nat.up(32n, 1n), p2.up(d, 32n, hd)))
  +e0 = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(i), z), U32.to_nat(1), 1n, {==})
  +e1 = Equal.trans(Nat, Nat.add(U32.to_nat(i), U32.to_nat(1)), Nat.add(U32.to_nat(i), 1n), 1n+k, e0,
    Equal.trans(Nat, Nat.add(U32.to_nat(i), 1n), 1n+U32.to_nat(i), 1n+k, Arr.BP.add.one(U32.to_nat(i)), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(i), k, hk)))
  +hs = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(i), U32.to_nat(1)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(1n+k, Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(i), U32.to_nat(1)), 1n+k, e1), h1)
  Equal.trans(Nat, U32.to_nat((i + 1 : U32)), Nat.add(U32.to_nat(i), U32.to_nat(1)), 1n+k, Arr.BP.U.add(i, 1, hs), e1)

# The lengths
# -----------

# t's leaves k, k + 1, .. are the list's lengths
def mirr(+dl: Nat, +t: Arr.D.BT, +l: List<&2, Nat>, +k: Nat) -> Bool:
  match l:
    case Nil{}:
      True{}
    case Con{+h, +r}:
      Bool.and(Nat.is_eq(U32.to_nat(Arr.AR.A.at(dl, t, k)), h), mirr(dl, t, r, 1n+k))

def mirr.hd(+dl: Nat, +t: Arr.D.BT, +h: Nat, +r: List<&2, Nat>, +k: Nat, +hm: {mirr(dl, t, Con{h, r}, k) == True{} : Bool}) -> {U32.to_nat(Arr.AR.A.at(dl, t, k)) == h : Nat}:
  eqt(U32.to_nat(Arr.AR.A.at(dl, t, k)), h, Arr.BP.and.l(Nat.is_eq(U32.to_nat(Arr.AR.A.at(dl, t, k)), h), mirr(dl, t, r, 1n+k), hm))

def mirr.tl(+dl: Nat, +t: Arr.D.BT, +h: Nat, +r: List<&2, Nat>, +k: Nat, +hm: {mirr(dl, t, Con{h, r}, k) == True{} : Bool}) -> {mirr(dl, t, r, 1n+k) == True{} : Bool}:
  Arr.BP.and.r(Nat.is_eq(U32.to_nat(Arr.AR.A.at(dl, t, k)), h), mirr(dl, t, r, 1n+k), hm)

def le.lt(+h: Nat, +m: Nat, +a: {Nat.is_le(h, m) == True{} : Bool}) -> {Nat.is_lt(h, 1n+m) == True{} : Bool}:
  match h m:
    case 0n m:
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+x, 1n) == True{} : Bool}, a)
    case 1n+(+x) 1n+(+y):
      le.lt(x, y, a)

def le15.hd(+h: Nat, +r: List<&2, Nat>, +hl: {S.all_le15(Con{h, r}) == True{} : Bool}) -> {Nat.is_lt(h, 16n) == True{} : Bool}:
  le.lt(h, 15n, Arr.BP.and.l(Nat.is_le(h, 15n), S.all_le15(r), hl))

# Counting
# --------

# the counts C after counting the lengths rest
def cgl(+rest: List<&2, Nat>, +C: Arr.D.BT) -> Arr.D.BT:
  match rest:
    case Nil{}:
      C
    case Con{+h, +t}:
      cgl(t, Arr.AR.A.put(4n, C, h, (Arr.AR.A.at(4n, C, h) + 1 : U32)))

def lt.of.add(+k: Nat, +m: Nat, +P: Nat, +h: {Nat.is_lt(Nat.add(k, 1n+m), 1n+P) == True{} : Bool}) -> {Nat.is_lt(Nat.add(k, m), P) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(1n+Nat.add(k, m), 1n+P), Nat.is_lt(Nat.add(k, 1n+m), 1n+P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+P), 1n+Nat.add(k, m), Nat.add(k, 1n+m), Equal.sym(Nat, Nat.add(k, 1n+m), 1n+Nat.add(k, m), Arr.C4.Nat.add_succ(k, m))), h)

# cnt_loop over the lengths k.. of a mirrored array is cgl
def CL(+dl: Nat, +hd: {Nat.is_lt(dl, 32n) == True{} : Bool}, +Lt: Arr.D.BT, +hp: {Arr.AR.perf(dl, Lt) == True{} : Bool}, +rest: List<&2, Nat>, +k: Nat, +i: U32, +hi: {U32.to_nat(i) == k : Nat}, +hm: {mirr(dl, Lt, rest, k) == True{} : Bool}, +hl: {S.all_le15(rest) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(k, S.lenl(rest)), 1n+Arr.AR.P2(dl)) == True{} : Bool}, +C: Arr.D.BT, +hC: {Arr.AR.perf(4n, C) == True{} : Bool}) -> {D.cnt_loop(S.lenl(rest), D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(C)}, i) == D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(cgl(rest, C))} : D.Cs}:
  match rest:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +hkm = lt.of.add(k, S.lenl(t), Arr.AR.P2(dl), hb)
      +hk = Arr.V.Lt.mono(k, S.lenl(t), Arr.AR.P2(dl), hkm)
      +hi2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), Arr.AR.P2(dl)), Nat.is_lt(k, Arr.AR.P2(dl)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.AR.P2(dl)), U32.to_nat(i), k, hi), hk)
      +v = Arr.AR.A.at(dl, Lt, U32.to_nat(i))
      +ev = Equal.trans(Nat, U32.to_nat(v), U32.to_nat(Arr.AR.A.at(dl, Lt, k)), h, Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(dl, Lt, z)), U32.to_nat(i), k, hi), mirr.hd(dl, Lt, h, t, k, hm))
      +hv = Equal.trans(Bool, Nat.is_lt(U32.to_nat(v), Arr.AR.P2(4n)), Nat.is_lt(h, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat(v), h, ev), le15.hd(h, t, hl))
      +W = (Arr.AR.A.at(4n, C, U32.to_nat(v)) + 1 : U32)
      +g1 = Arr.AR.get.ok(dl, Arr.AR.toArr(Lt), Lt, {==}, hp, hd, i, hi2)
      +g2 = Arr.AR.get.ok(4n, Arr.AR.toArr(C), C, {==}, hC, {==}, v, hv)
      +s1 = Arr.AR.set.ok(4n, Arr.AR.toArr(C), C, {==}, hC, {==}, v, W, hv)
      +C2 = Arr.AR.A.put(4n, C, h, (Arr.AR.A.at(4n, C, h) + 1 : U32))
      +ec = Equal.cong(Nat, Arr.D.BT, z => Arr.AR.A.put(4n, C, z, (Arr.AR.A.at(4n, C, z) + 1 : U32)), U32.to_nat(v), h, ev)
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(1n+k, S.lenl(t)), 1n+Arr.AR.P2(dl)), Nat.is_lt(Nat.add(k, S.lenl(t)), Arr.AR.P2(dl)), True{}, {==}, hkm)
      +ih = CL(dl, hd, Lt, hp, t, 1n+k, (i + 1 : U32), inc(dl, hd, i, k, hi, hk), mirr.tl(dl, Lt, h, t, k, hm), Arr.BP.and.r(Nat.is_le(h, 15n), S.all_le15(t), hl), hb2, C2, Arr.AR.perf.put(4n, C, h, (Arr.AR.A.at(4n, C, h) + 1 : U32), hC))
      L0 : D.Cs = D.cnt_loop(S.lenl(t), D.cnt_at(Array.get(U32, Arr.AR.toArr(Lt), i), Arr.AR.toArr(C)), (i + 1 : U32))
      L1 : D.Cs = D.cnt_loop(S.lenl(t), D.cnt_set(Arr.AR.toArr(Lt), v, Array.get(U32, Arr.AR.toArr(C), v)), (i + 1 : U32))
      L2 : D.Cs = D.cnt_loop(S.lenl(t), D.Cs{Arr.AR.toArr(Lt), Array.set(U32, Arr.AR.toArr(C), v, W)}, (i + 1 : U32))
      L3 : D.Cs = D.cnt_loop(S.lenl(t), D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(Arr.AR.A.put(4n, C, U32.to_nat(v), W))}, (i + 1 : U32))
      L4 : D.Cs = D.cnt_loop(S.lenl(t), D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(C2)}, (i + 1 : U32))
      R : D.Cs = D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(cgl(t, C2))}
      Equal.trans(D.Cs, L0, L1, R, Equal.cong(Array<U32> & U32, D.Cs, r => D.cnt_loop(S.lenl(t), D.cnt_at(r, Arr.AR.toArr(C)), (i + 1 : U32)), Array.get(U32, Arr.AR.toArr(Lt), i), (Arr.AR.toArr(Lt), v), g1),
        Equal.trans(D.Cs, L1, L2, R, Equal.cong(Array<U32> & U32, D.Cs, r => D.cnt_loop(S.lenl(t), D.cnt_set(Arr.AR.toArr(Lt), v, r), (i + 1 : U32)), Array.get(U32, Arr.AR.toArr(C), v), (Arr.AR.toArr(C), Arr.AR.A.at(4n, C, U32.to_nat(v))), g2),
          Equal.trans(D.Cs, L2, L3, R, Equal.cong(Array<U32>, D.Cs, a => D.cnt_loop(S.lenl(t), D.Cs{Arr.AR.toArr(Lt), a}, (i + 1 : U32)), Array.set(U32, Arr.AR.toArr(C), v, W), Arr.AR.toArr(Arr.AR.A.put(4n, C, U32.to_nat(v), W)), s1),
            Equal.trans(D.Cs, L3, L4, R, Equal.cong(Arr.D.BT, D.Cs, x => D.cnt_loop(S.lenl(t), D.Cs{Arr.AR.toArr(Lt), Arr.AR.toArr(x)}, (i + 1 : U32)), Arr.AR.A.put(4n, C, U32.to_nat(v), W), C2, ec), ih))))

def eq.comm(+a: Nat, +b: Nat) -> {Nat.is_eq(a, b) == Nat.is_eq(b, a) : Bool}:
  match a b:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      {==}
    case 1n+(+x) 1n+(+y):
      eq.comm(x, y)

# one count bumped: entry x gains 1 if the length was x
def bump.at(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +C: Arr.D.BT, +hC: {Arr.AR.perf(4n, C) == True{} : Bool}, +h: Nat, +hh: {Nat.is_lt(h, 16n) == True{} : Bool}, +x: Nat, +hx: {Nat.is_lt(x, 16n) == True{} : Bool}, +hv: {Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, C, x)), Arr.AR.P2(d0)) == True{} : Bool}, +b: Bool, +eb: {Nat.is_eq(h, x) == b : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, Arr.AR.A.put(4n, C, h, (Arr.AR.A.at(4n, C, h) + 1 : U32)), x)) == Nat.add(U32.to_nat(Arr.AR.A.at(4n, C, x)), H.pk(Nat.is_eq(h, x))) : Nat}:
  match b:
    case True{}:
      +ex = eqt(h, x, eb)
      +V = Arr.AR.A.at(4n, C, h)
      +hv2 = Equal.trans(Bool, Nat.is_lt(U32.to_nat(V), Arr.AR.P2(d0)), Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, C, x)), Arr.AR.P2(d0)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(Arr.AR.A.at(4n, C, z)), Arr.AR.P2(d0)), h, x, ex), hv)
      +e1 = Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(4n, Arr.AR.A.put(4n, C, h, (V + 1 : U32)), h), (V + 1 : U32), Arr.AR.at.put.same(4n, C, h, (V + 1 : U32), hC))
      +e2 = inc(d0, hd0, V, U32.to_nat(V), {==}, hv2)
      +e3 = Equal.trans(Nat, Nat.add(U32.to_nat(V), H.pk(Nat.is_eq(h, h))), Nat.add(U32.to_nat(V), 1n), 1n+U32.to_nat(V), Equal.cong(Bool, Nat, c => Nat.add(U32.to_nat(V), H.pk(c)), Nat.is_eq(h, h), True{}, H.eqr(h)), Arr.BP.add.one(U32.to_nat(V)))
      %ex : {U32.to_nat(Arr.AR.A.at(4n, Arr.AR.A.put(4n, C, h, (Arr.AR.A.at(4n, C, h) + 1 : U32)), _)) == Nat.add(U32.to_nat(Arr.AR.A.at(4n, C, _)), H.pk(Nat.is_eq(h, _))) : Nat}
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, Arr.AR.A.put(4n, C, h, (V + 1 : U32)), h)), 1n+U32.to_nat(V), Nat.add(U32.to_nat(V), H.pk(Nat.is_eq(h, h))), Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, Arr.AR.A.put(4n, C, h, (V + 1 : U32)), h)), U32.to_nat((V + 1 : U32)), 1n+U32.to_nat(V), e1, e2), Equal.sym(Nat, Nat.add(U32.to_nat(V), H.pk(Nat.is_eq(h, h))), 1n+U32.to_nat(V), e3))
    case False{}:
      +V = Arr.AR.A.at(4n, C, h)
      +ne = Equal.trans(Bool, Nat.is_eq(x, h), Nat.is_eq(h, x), False{}, eq.comm(x, h), eb)
      +e1 = Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(4n, Arr.AR.A.put(4n, C, h, (V + 1 : U32)), x), Arr.AR.A.at(4n, C, x), Arr.AR.at.put.other(4n, C, h, x, (V + 1 : U32), hC, hh, hx, ne))
      +e2 = Equal.trans(Nat, Nat.add(U32.to_nat(Arr.AR.A.at(4n, C, x)), H.pk(Nat.is_eq(h, x))), Nat.add(U32.to_nat(Arr.AR.A.at(4n, C, x)), 0n), U32.to_nat(Arr.AR.A.at(4n, C, x)), Equal.cong(Bool, Nat, c => Nat.add(U32.to_nat(Arr.AR.A.at(4n, C, x)), H.pk(c)), Nat.is_eq(h, x), False{}, eb), Arr.C4.Nat.add_zero(U32.to_nat(Arr.AR.A.at(4n, C, x))))
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, Arr.AR.A.put(4n, C, h, (V + 1 : U32)), x)), U32.to_nat(Arr.AR.A.at(4n, C, x)), Nat.add(U32.to_nat(Arr.AR.A.at(4n, C, x)), H.pk(Nat.is_eq(h, x))), e1, Equal.sym(Nat, Nat.add(U32.to_nat(Arr.AR.A.at(4n, C, x)), H.pk(Nat.is_eq(h, x))), U32.to_nat(Arr.AR.A.at(4n, C, x)), e2))

def bnd(+a: Nat, +b: Bool, +m: Nat, +Q: Nat, +h: {Nat.is_lt(Nat.add(a, 1n+m), Q) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(a, H.pk(b)), m), Q) == True{} : Bool}:
  match b:
    case True{}:
      +h1 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(a, m), Q), Nat.is_lt(Nat.add(a, 1n+m), Q), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Q), 1n+Nat.add(a, m), Nat.add(a, 1n+m), Equal.sym(Nat, Nat.add(a, 1n+m), 1n+Nat.add(a, m), Arr.C4.Nat.add_succ(a, m))), h)
      Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(a, 1n), m), Q), Nat.is_lt(1n+Nat.add(a, m), Q), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, m), Q), Nat.add(a, 1n), 1n+a, Arr.BP.add.one(a)), h1)
    case False{}:
      +h1 = Equal.trans(Bool, Nat.is_lt(1n+Nat.add(a, m), Q), Nat.is_lt(Nat.add(a, 1n+m), Q), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Q), 1n+Nat.add(a, m), Nat.add(a, 1n+m), Equal.sym(Nat, Nat.add(a, 1n+m), 1n+Nat.add(a, m), Arr.C4.Nat.add_succ(a, m))), h)
      Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(a, 0n), m), Q), Nat.is_lt(Nat.add(a, m), Q), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, m), Q), Nat.add(a, 0n), a, Arr.C4.Nat.add_zero(a)), Arr.BP.lt.trans(Nat.add(a, m), 1n+Nat.add(a, m), Q, H.lt.self0(Nat.add(a, m)), h1))

# entry x of the counts gains the lengths equal to x
def CG(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +rest: List<&2, Nat>, +C: Arr.D.BT, +hC: {Arr.AR.perf(4n, C) == True{} : Bool}, +x: Nat, +hx: {Nat.is_lt(x, 16n) == True{} : Bool}, +hl: {S.all_le15(rest) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(U32.to_nat(Arr.AR.A.at(4n, C, x)), S.lenl(rest)), Arr.AR.P2(d0)) == True{} : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, cgl(rest, C), x)) == Nat.add(U32.to_nat(Arr.AR.A.at(4n, C, x)), S.hcnt(rest, S.lenl(rest), x)) : Nat}:
  match rest:
    case Nil{}:
      Equal.sym(Nat, Nat.add(U32.to_nat(Arr.AR.A.at(4n, C, x)), 0n), U32.to_nat(Arr.AR.A.at(4n, C, x)), Arr.C4.Nat.add_zero(U32.to_nat(Arr.AR.A.at(4n, C, x))))
    case Con{+h, +t}:
      +a = U32.to_nat(Arr.AR.A.at(4n, C, x))
      +P = H.pk(Nat.is_eq(h, x))
      +C2 = Arr.AR.A.put(4n, C, h, (Arr.AR.A.at(4n, C, h) + 1 : U32))
      +hv = Arr.V.Lt.mono(a, 1n+S.lenl(t), Arr.AR.P2(d0), hb)
      +st = bump.at(d0, hd0, C, hC, h, le15.hd(h, t, hl), x, hx, hv, Nat.is_eq(h, x), {==})
      +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(Arr.AR.A.at(4n, C2, x)), S.lenl(t)), Arr.AR.P2(d0)), Nat.is_lt(Nat.add(Nat.add(a, P), S.lenl(t)), Arr.AR.P2(d0)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, S.lenl(t)), Arr.AR.P2(d0)), U32.to_nat(Arr.AR.A.at(4n, C2, x)), Nat.add(a, P), st), bnd(a, Nat.is_eq(h, x), S.lenl(t), Arr.AR.P2(d0), hb))
      +ih = CG(d0, hd0, t, C2, Arr.AR.perf.put(4n, C, h, (Arr.AR.A.at(4n, C, h) + 1 : U32), hC), x, hx, Arr.BP.and.r(Nat.is_le(h, 15n), S.all_le15(t), hl), hb2)
      +Ht = S.hcnt(t, S.lenl(t), x)
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, cgl(t, C2), x)), Nat.add(U32.to_nat(Arr.AR.A.at(4n, C2, x)), Ht), Nat.add(a, Nat.add(P, Ht)), ih,
        Equal.trans(Nat, Nat.add(U32.to_nat(Arr.AR.A.at(4n, C2, x)), Ht), Nat.add(Nat.add(a, P), Ht), Nat.add(a, Nat.add(P, Ht)), Equal.cong(Nat, Nat, z => Nat.add(z, Ht), U32.to_nat(Arr.AR.A.at(4n, C2, x)), Nat.add(a, P), st), Arr.C4.Nat.add_assoc(a, P, Ht)))

def cgl.perf(+rest: List<&2, Nat>, +C: Arr.D.BT, +hC: {Arr.AR.perf(4n, C) == True{} : Bool}) -> {Arr.AR.perf(4n, cgl(rest, C)) == True{} : Bool}:
  match rest:
    case Nil{}:
      hC
    case Con{+h, +t}:
      cgl.perf(t, Arr.AR.A.put(4n, C, h, (Arr.AR.A.at(4n, C, h) + 1 : U32)), Arr.AR.perf.put(4n, C, h, (Arr.AR.A.at(4n, C, h) + 1 : U32), hC))

# the counts with the length-0 entry cleared, as both tables use them
def Cz(+ls: List<&2, Nat>) -> Arr.D.BT:
  Arr.AR.A.put(4n, cgl(ls, Pk.Zt(4n)), 0n, 0)

def Cz.perf(+ls: List<&2, Nat>) -> {Arr.AR.perf(4n, Cz(ls)) == True{} : Bool}:
  Arr.AR.perf.put(4n, cgl(ls, Pk.Zt(4n)), 0n, 0, cgl.perf(ls, Pk.Zt(4n), Pk.Zt.perf(4n)))

# entry x of Cz is hcount(x)
def Cz.at(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +ls: List<&2, Nat>, +hl: {S.all_le15(ls) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(ls), Arr.AR.P2(d0)) == True{} : Bool}, +x: Nat, +hx: {Nat.is_lt(x, 16n) == True{} : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, Cz(ls), x)) == S.hcount(ls, x) : Nat}:
  match x:
    case 0n:
      Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(4n, Cz(ls), 0n), 0, Arr.AR.at.put.same(4n, cgl(ls, Pk.Zt(4n)), 0n, 0, cgl.perf(ls, Pk.Zt(4n), Pk.Zt.perf(4n))))
    case 1n+(+m):
      +G = cgl(ls, Pk.Zt(4n))
      +e1 = Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(4n, Cz(ls), 1n+m), Arr.AR.A.at(4n, G, 1n+m), Arr.AR.at.put.other(4n, G, 0n, 1n+m, 0, cgl.perf(ls, Pk.Zt(4n), Pk.Zt.perf(4n)), {==}, hx, {==}))
      +z0 = Equal.cong(U32, Nat, w => U32.to_nat(w), Arr.AR.A.at(4n, Pk.Zt(4n), 1n+m), 0, Pk.Zt.at(4n, 1n+m))
      +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(Arr.AR.A.at(4n, Pk.Zt(4n), 1n+m)), S.lenl(ls)), Arr.AR.P2(d0)), Nat.is_lt(S.lenl(ls), Arr.AR.P2(d0)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, S.lenl(ls)), Arr.AR.P2(d0)), U32.to_nat(Arr.AR.A.at(4n, Pk.Zt(4n), 1n+m)), 0n, z0), hn)
      +cg = CG(d0, hd0, ls, Pk.Zt(4n), Pk.Zt.perf(4n), 1n+m, hx, hl, hb)
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, Cz(ls), 1n+m)), U32.to_nat(Arr.AR.A.at(4n, G, 1n+m)), S.hcount(ls, 1n+m), e1,
        Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, G, 1n+m)), Nat.add(U32.to_nat(Arr.AR.A.at(4n, Pk.Zt(4n), 1n+m)), S.hcnt(ls, S.lenl(ls), 1n+m)), S.hcount(ls, 1n+m), cg,
          Equal.cong(Nat, Nat, z => Nat.add(z, S.hcnt(ls, S.lenl(ls), 1n+m)), U32.to_nat(Arr.AR.A.at(4n, Pk.Zt(4n), 1n+m)), 0n, z0)))

# a mirror at offset k gives every leaf k + j, j below the list's length
def mirr.nth(+dl: Nat, +t: Arr.D.BT, +l: List<&2, Nat>, +k: Nat, +hm: {mirr(dl, t, l, k) == True{} : Bool}, +j: Nat, +hj: {Nat.is_lt(j, S.lenl(l)) == True{} : Bool}) -> {U32.to_nat(Arr.AR.A.at(dl, t, Nat.add(j, k))) == S.nth(l, j) : Nat}:
  match l j:
    case Nil{} j:
      Arr.C1.Bool.clash.ft({U32.to_nat(Arr.AR.A.at(dl, t, Nat.add(j, k))) == S.nth([], j) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(j, 0n), True{}, Equal.sym(Bool, Nat.is_lt(j, 0n), False{}, Arr.V.Lt.no0(j)), hj))
    case Con{+h, +r} 0n:
      mirr.hd(dl, t, h, r, k, hm)
    case Con{+h, +r} 1n+(+i):
      +ih = mirr.nth(dl, t, r, 1n+k, mirr.tl(dl, t, h, r, k, hm), i, hj)
      Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(dl, t, 1n+Nat.add(i, k))), U32.to_nat(Arr.AR.A.at(dl, t, Nat.add(i, 1n+k))), S.nth(r, i), Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(dl, t, z)), 1n+Nat.add(i, k), Nat.add(i, 1n+k), Equal.sym(Nat, Nat.add(i, 1n+k), 1n+Nat.add(i, k), Arr.C4.Nat.add_succ(i, k))), ih)

def mirr.at(+dl: Nat, +t: Arr.D.BT, +l: List<&2, Nat>, +hm: {mirr(dl, t, l, 0n) == True{} : Bool}, +j: Nat, +hj: {Nat.is_lt(j, S.lenl(l)) == True{} : Bool}) -> {U32.to_nat(Arr.AR.A.at(dl, t, j)) == S.nth(l, j) : Nat}:
  +e = mirr.nth(dl, t, l, 0n, hm, j, hj)
  %Arr.C4.Nat.add_zero(j) : {U32.to_nat(Arr.AR.A.at(dl, t, _)) == S.nth(l, j) : Nat}
  e

# the length list's entries are at most 15
def le15.nth(+l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +j: Nat) -> {Nat.is_lt(S.nth(l, j), 16n) == True{} : Bool}:
  match l j:
    case Nil{} j:
      {==}
    case Con{+h, +r} 0n:
      le15.hd(h, r, hl)
    case Con{+h, +r} 1n+(+i):
      le15.nth(r, Arr.BP.and.r(Nat.is_le(h, 15n), S.all_le15(r), hl), i)
