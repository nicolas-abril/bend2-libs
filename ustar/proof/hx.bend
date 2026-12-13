# Pieces of the old pax-aware header read used elsewhere: a run of
# characters read back at the list level (RDS), U32 order from Nat order
# (ULE), pad32 below 512 (PDL), slen of a name below 4097 bytes (NLN).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/packed.bend as Pk
import ./tar3.bend as T3
import ./tar4.bend as T4
import ../ustar.bend as Ustar
import ./px.bend as PX
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

# Names
# -----

# Reading bytes back
# ------------------

# the bytes [j, j + |S|) of the packed archive are S
def RDS(+d: Nat, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +xs: List<&2, U32>, +hl: {Nat.is_lt(Pk.lenn(Lk.rev_onto(xs, [])), Lk.Bd(d)) == True{} : Bool}, +pre2: List<&2, U32>, +S: String, +post: List<&2, U32>, +hx2: {xs == BL.app(pre2, BL.app(BL.str_bytes(S), post)) : List<&2, U32>}, +j: U32, +hj: {U32.to_nat(j) == Pk.lenn(pre2) : Nat}, +k: U32, +hk: {U32.to_nat(k) == String.length(S) : Nat}, +hc: {BL.chars_ok(S) == True{} : Bool}, +hb: {Nat.is_lt(Nat.add(Pk.lenn(pre2), String.length(S)), Lk.Bd(d)) == True{} : Bool}) -> {Ustar.bytes_str(Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), j, k) == (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), S) : Array<U32> & String}:
  +L = Pk.lenn(pre2)
  +N = String.length(S)
  +Z = BL.app(BL.str_bytes(S), post)
  +e1 = T4.HSL(d, hd, h2, Lk.rev_onto(xs, []), hl, N, L, SNil{}, j, hj, hb)
  +e2 = Equal.trans(String, T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, L, SNil{}), Ustar.srev(S, SNil{}),
    Equal.cong(List<&2, U32>, String, l => T3.RSp(Lk.rev_onto(l, []), N, L, SNil{}), xs, BL.app(pre2, Z), hx2),
    Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, L, SNil{}), T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, Nat.add(L, 0n), SNil{}), Ustar.srev(S, SNil{}),
      Equal.cong(Nat, String, P => T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, P, SNil{}), L, Nat.add(L, 0n), Equal.sym(Nat, Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L))),
      Equal.trans(String, T3.RSp(Lk.rev_onto(BL.app(pre2, Z), []), N, Nat.add(L, 0n), SNil{}), T3.RSi(Z, N, 0n, SNil{}), Ustar.srev(S, SNil{}), T3.RSE(pre2, Z, N, 0n, SNil{}), T3.RSs(S, post, SNil{}, hc))))
  +e3 = Equal.trans(Ustar.Hs2, Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{})}, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(S, SNil{})}, e1, Equal.cong(String, Ustar.Hs2, s => Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s}, T3.RSp(Lk.rev_onto(xs, []), N, L, SNil{}), Ustar.srev(S, SNil{}), e2))
  Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(U32.to_nat(k), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j)), Ustar.hs_of(Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j)), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), S),
    Equal.cong(Nat, Array<U32> & String, z => Ustar.hs_of(Ustar.hs_loop(z, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j)), U32.to_nat(k), N, hk),
    Equal.trans(Array<U32> & String, Ustar.hs_of(Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j)), Ustar.hs_of(Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(S, SNil{})}), (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), S),
      Equal.cong(Ustar.Hs2, Array<U32> & String, h => Ustar.hs_of(h), Ustar.hs_loop(N, Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), SNil{}}, j), Ustar.Hs2{Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), Ustar.srev(S, SNil{})}, e3),
      Equal.cong(String, Array<U32> & String, s => (Arr.AR.toArr(Pk.packr(d, Lk.rev_onto(xs, []))), s), Ustar.srev(Ustar.srev(S, SNil{}), SNil{}), S, T3.srev2(S))))

# Byte lists
# ----------

# a U32 at most another, from their values
def ULE(+a: U32, +b: U32, +A: Nat, +B: Nat, +ha: {U32.to_nat(a) == A : Nat}, +hb: {U32.to_nat(b) == B : Nat}, +h: {Nat.is_lt(A, 1n+B) == True{} : Bool}) -> {U32.is_le(a, b) == True{} : Bool}:
  Equal.trans(Bool, U32.is_le(a, b), Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), True{}, Arr.BP.U.le(a, b),
    Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Bool.not(Nat.is_lt(B, A)), True{},
      Equal.trans(Bool, Bool.not(Nat.is_lt(U32.to_nat(b), U32.to_nat(a))), Bool.not(Nat.is_lt(B, U32.to_nat(a))), Bool.not(Nat.is_lt(B, A)), Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(z, U32.to_nat(a))), U32.to_nat(b), B, hb), Equal.cong(Nat, Bool, z => Bool.not(Nat.is_lt(B, z)), U32.to_nat(a), A, ha)),
      Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(B, A), False{}, Nt.le.flip(A, B, h))))

# The head's length
# -----------------

# a padding is below 512
def PDL(+n: U32) -> {Nat.is_lt(U32.to_nat(Ustar.pad32(n)), 512n) == True{} : Bool}:
  Nt.d512.lt((512 - n % 512 : U32))

# a name of at most 4096 bytes is counted right
def NLN(+name: String, +hb: {Nat.is_lt(String.length(name), 4097n) == True{} : Bool}) -> {U32.to_nat(Ustar.slen(name, 0)) == String.length(name) : Nat}:
  +L = String.length(name)
  +h1 = Arr.BP.lt.trans(L, 4097n, Lk.Bd(11n), hb, {==})
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, 0n), Lk.Bd(11n)), Nat.is_lt(L, Lk.Bd(11n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Lk.Bd(11n)), Nat.add(L, 0n), L, Arr.C4.Nat.add_zero(L)), h1)
  Equal.trans(Nat, U32.to_nat(Ustar.slen(name, 0)), Nat.add(L, 0n), L, PX.SLN(name, 0, 0n, {==}, h2), Arr.C4.Nat.add_zero(L))
