# Huffman layer, arrays: the lengths array mirrors a list, and cnt_loop
# counts it (shared by the encoder's tb_of and the decoder's huf_build).
import Base
import ./spec.bend as S
import ./array.bend as Arr
import ./hmath.bend as H
import ../deflate.bend as D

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
