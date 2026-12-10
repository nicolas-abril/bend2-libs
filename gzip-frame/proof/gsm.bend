# The streaming reader's CRC and count (law source_complete; gralha-deflate's
# PROOF-PLAN.md, "Streaming"): after a run, reader.bend's mem_new CRCs and
# counts the output window's new bytes [from, pos). With the window holding
# the bytes xs after acc (packed, most recent first: rev_onto(xs, acc)),
# from at |acc| and pos at |acc| + |xs|, and the counts within 2^30, the
# CRC goes on over xs (crc32's segment_any, crcu's SEGX) and both counts
# grow by |xs| (MN).
import Base
import ../reader.bend as Rr
import ../../deflate/deflate.bend as D
import ../../deflate/window.bend as Wn
import ../../crc32/crc32.bend as Crc32
import ../../crc32/proof/crcu.bend as Cu
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../proof-kit/nat.bend as Nt

# Exported: the new bytes' count, pos - from, is |xs|
def KN(+acc: List<&2, U32>, +xs: List<&2, U32>, +pos: U32, +from: U32, +hf: {U32.to_nat(from) == Pk.lenn(acc) : Nat}, +hp: {U32.to_nat(pos) == Nat.add(Pk.lenn(acc), Pk.lenn(xs)) : Nat}) -> {U32.to_nat((pos - from : U32)) == Pk.lenn(xs) : Nat}:
  +A = Pk.lenn(acc)
  +X = Pk.lenn(xs)
  +g0 = Nt.le.flip(A, Nat.add(A, X), Nt.le.addr(A, X))
  +hge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(pos), U32.to_nat(from)), Nat.is_lt(Nat.add(A, X), U32.to_nat(from)), False{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(from)), U32.to_nat(pos), Nat.add(A, X), hp),
    Equal.trans(Bool, Nat.is_lt(Nat.add(A, X), U32.to_nat(from)), Nat.is_lt(Nat.add(A, X), A), False{},
      Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(A, X), z), U32.to_nat(from), A, hf), g0))
  Equal.trans(Nat, U32.to_nat((pos - from : U32)), Nat.sub(U32.to_nat(pos), U32.to_nat(from)), X, Arr.BP.U.sub(pos, from, hge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(pos), U32.to_nat(from)), Nat.sub(Nat.add(A, X), U32.to_nat(from)), X,
      Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(from)), U32.to_nat(pos), Nat.add(A, X), hp),
      Equal.trans(Nat, Nat.sub(Nat.add(A, X), U32.to_nat(from)), Nat.sub(Nat.add(A, X), A), X,
        Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(A, X), z), U32.to_nat(from), A, hf),
        Arr.V.Sub.add(A, X))))

# Exported: mem_new CRCs xs and counts |xs|, then reads the run's phase
def MN(+e: Nat, +hd: {Nat.is_lt(e, 32n) == True{} : Bool}, +h2: {Nat.is_lt(2n+e, 32n) == True{} : Bool}, +acc: List<&2, U32>, +xs: List<&2, U32>, +hb: {Nat.is_lt(Nat.add(Pk.lenn(acc), Pk.lenn(xs)), Lk.Bd(e)) == True{} : Bool}, -br: D.Br, +pos: U32, +from: U32, +hf: {U32.to_nat(from) == Pk.lenn(acc) : Nat}, +hp: {U32.to_nat(pos) == Nat.add(Pk.lenn(acc), Pk.lenn(xs)) : Nat}, -ph: Wn.Ph, -last: Bool, +crc: U32, +cnt: U32, +total: U32, +eof: Bool, +hfit: {Bool.and(U32.is_le((total + (pos - from : U32) : U32), 1073741824), U32.is_le((pos - from : U32), 1073741824)) == True{} : Bool}) -> {Rr.mem_new(Wn.Wz{br, Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(xs, acc))), pos, ph, last}, crc, cnt, total, from, eof) == Rr.mem_ph(ph, br, Arr.AR.toArr(Pk.packr(e, Lk.rev_onto(xs, acc))), pos, last, Crc32.list(crc, xs), (cnt + (pos - from : U32) : U32), (total + (pos - from : U32) : U32), eof) : Rr.Rd}:
  +K = (pos - from : U32)
  +OUT = Pk.packr(e, Lk.rev_onto(xs, acc))
  +FIT = Bool.and(U32.is_le((total + K : U32), 1073741824), U32.is_le(K, 1073741824))
  Equal.trans(Rr.Rd, Rr.mem_fits(FIT, Crc32.fast(Arr.AR.toArr(OUT), from, K, crc), br, ph, pos, last, (cnt + K : U32), (total + K : U32), eof), Rr.mem_fits(True{}, Crc32.fast(Arr.AR.toArr(OUT), from, K, crc), br, ph, pos, last, (cnt + K : U32), (total + K : U32), eof), Rr.mem_ph(ph, br, Arr.AR.toArr(OUT), pos, last, Crc32.list(crc, xs), (cnt + K : U32), (total + K : U32), eof),
    Equal.cong(Bool, Rr.Rd, b => Rr.mem_fits(b, Crc32.fast(Arr.AR.toArr(OUT), from, K, crc), br, ph, pos, last, (cnt + K : U32), (total + K : U32), eof), FIT, True{}, hfit),
    Equal.cong(Array<U32> & U32, Rr.Rd, r => Rr.mem_fits(True{}, r, br, ph, pos, last, (cnt + K : U32), (total + K : U32), eof), Crc32.fast(Arr.AR.toArr(OUT), from, K, crc), (Arr.AR.toArr(OUT), Crc32.list(crc, xs)),
      Cu.SEGX(e, hd, h2, acc, xs, hb, from, hf, K, KN(acc, xs, pos, from, hf, hp), crc)))
