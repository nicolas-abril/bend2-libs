# The batched stream against SPEC.bend for inputs of any size (LAWS.bend's
# conforms_stream_u64). conforms_stream (cr9's CS.c) is capped only where
# its per-batch list is built: bln3's BLc reads each batch's exact U32
# count off the whole input's 1 GiB bound and walks batches_ok's 2^13
# counter. Here BLF builds stl1's BL from batches_fit instead (each batch's
# count exact and batch_ok: ssz's HBF gives its 2^24 room with the
# dictionary, carry's at most 32 KiB whatever came before), at Cb = 183,
# by recursion over a Data copy of the batches, with no count and no
# total. stl1's SFOLD folds them and cr9's CS.go reads the fold as an
# Inflate, as before; neither has a bound.
import Base
import ../SPEC.bend as S
import ./spec.bend as Sp
import ./stl1.bend as F
import ./stl2.bend as St2
import ./bln3.bend as B3
import ./ssz.bend as Sz
import ./cr9.bend as Cr9
import ../roundtrip.bend as R
import ../batches.bend as Bt
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../byte-words/lists.bend as BL

# stl1's BL for a Data list of batches that fit, from history H
def BLF(cl: List<&2, List<&2, U32>>, +level: U32, +H: List<&2, U32>, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +fit: {Bt.batches_fit(Lk.up(cl)) == True{} : Bool}) -> F.BL(level, Lk.up(cl), H, Q, 183n):
  match cl:
    case Nil{}:
      {==}
    case Con{+b, r}:
      match r:
        case Nil{}:
          +hb = St2.ANDL(Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b)), True{}, fit)
          +h24 = Sz.HBF(H, b, St2.ANDL(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b), hb), St2.ANDR(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b), hb))
          B3.CU1(level, H, b, Q, 183n, (B3.BRH.all(level, U32.is_eq(level, 0), {==}, H, b, True{}, h24, Q, eQ), B3.BLEN.all(level, U32.is_eq(level, 0), {==}, H, b, True{}, h24, 183n, {==})))
        case Con{+c, +u}:
          +hb = St2.ANDL(Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b)), Bt.batches_fit(Con{c, Lk.up(u)}), fit)
          +hr = St2.ANDR(Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b)), Bt.batches_fit(Con{c, Lk.up(u)}), fit)
          +h24 = Sz.HBF(H, b, St2.ANDL(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b), hb), St2.ANDR(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b), hb))
          B3.CU2(level, H, b, c, u, Q, 183n,
            ((B3.BRH.all(level, U32.is_eq(level, 0), {==}, H, b, False{}, h24, Q, eQ), B3.BLEN.all(level, U32.is_eq(level, 0), {==}, H, b, False{}, h24, 183n, {==})),
             B3.CU3(level, R.push_bytes(b, H), c, u, Q, 183n, BLF(Con{c, u}, level, R.push_bytes(b, H), Q, eQ, hr))))

# the law on a Data copy c of the batches (at least one: the empty list's
# count is 0)
def CU(+level: U32, +c: List<&2, List<&2, U32>>, +Q: Nat, +eQ: {Sp.p2(15n) == Q : Nat}, +fit: {Bt.batches_fit(Lk.up(c)) == True{} : Bool}, +ne: {Nat.is_lt(0n, Bt.batch_count(Lk.up(c))) == True{} : Bool}) -> S.Inflate<R.stream_bytes(level, Lk.up(c)), BL.bytes(R.all_bytes(Lk.up(c))), []>:
  match c:
    case Nil{}:
      Arr.C1.Bool.clash.ft(S.Inflate<R.stream_bytes(level, Lk.up([])), BL.bytes(R.all_bytes(Lk.up([]))), []>, ne)
    case Con{+b, +t}:
      Cr9.CS.go(level, b, t, Q, eQ, 183n, F.SFOLD(Lk.up(t), b, level, [], Q, 183n, BLF(Con{b, t}, level, [], Q, eQ, fit)))

# the count's fact for the copy
def NEc(-bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +ec: {Lk.up(c) == bs : List<&1, List<&2, U32>>}, +ne: {Nat.is_lt(0n, Bt.batch_count(bs)) == True{} : Bool}) -> {Nat.is_lt(0n, Bt.batch_count(Lk.up(c))) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(0n, Bt.batch_count(Lk.up(c))), Nat.is_lt(0n, Bt.batch_count(bs)), True{}, Equal.cong(List<&1, List<&2, U32>>, Bool, l => Nat.is_lt(0n, Bt.batch_count(l)), Lk.up(c), bs, ec), ne)

# Exported: the law for bs, given a Data copy c (up(c) == bs)
def CSU.c(+level: U32, -bs: List<&1, List<&2, U32>>, +c: List<&2, List<&2, U32>>, +ec: {Lk.up(c) == bs : List<&1, List<&2, U32>>}, +fit: {Bt.batches_fit(bs) == True{} : Bool}, +ne: {Nat.is_lt(0n, Bt.batch_count(bs)) == True{} : Bool}) -> S.Inflate<R.stream_bytes(level, bs), BL.bytes(R.all_bytes(bs)), []>:
  Cr9.CS.tr(level, Lk.up(c), bs, ec, CU(level, c, Sp.p2(15n), {==}, Sz.FITc(bs, c, ec, fit), NEc(bs, c, ec, ne)))

# Exported: LAWS.bend's conforms_stream_u64, through a Data copy (Lk.DUP)
def CSU(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +fit: {Bt.batches_fit(bs) == True{} : Bool}, +ne: {Nat.is_lt(0n, Bt.batch_count(bs)) == True{} : Bool}) -> S.Inflate<R.stream_bytes(level, bs), BL.bytes(R.all_bytes(bs)), []>:
  match r:
    case (+c, +ec):
      CSU.c(level, bs, c, ec, fit, ne)
