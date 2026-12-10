# tar -z's gzip stream against SPEC.bend for inputs of any size (law
# conforms_u64): gcf2's member, with its compressed data gralha-deflate's
# conforms_stream_u64 (cfu's CU: batches_fit, at least one batch, no count
# or total bound) and ISIZE the bytes' count modulo 2^32, U32.from_nat of
# it, which is SPEC's own ISIZE with no bound (HTU; gcf2's HT needed the
# count under 2^30 to equal BL.len).
import Base
import ../SPEC.bend as G
import ../../deflate/proof/spec.bend as Sm
import ../../deflate/proof/top0.bend as T0
import ../../deflate/proof/cfu.bend as Cu
import ../../deflate/proof/ssz.bend as Sz
import ../../deflate/roundtrip.bend as R
import ../../deflate/batches.bend as Bt
import ../roundtrip.bend as GR
import ../gzip.bend as Gz
import ./gcf1.bend as G1
import ./gcf2.bend as G2
import ../../crc32/crc32.bend as Crc32
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ../../byte-words/words.bend as Words
import ../../byte-words/lists.bend as BL

# the count, as SPEC reads it
def LN(+xs: List<&2, U32>) -> {Pk.lenn(xs) == List.length(&2, U32, BL.bytes(xs)) : Nat}:
  Equal.trans(Nat, Pk.lenn(xs), Pk.lenn(BL.bytes(xs)), List.length(&2, U32, BL.bytes(xs)), Equal.sym(Nat, Pk.lenn(BL.bytes(xs)), Pk.lenn(xs), T0.bytes.len(xs)), Equal.sym(Nat, List.length(&2, U32, BL.bytes(xs)), Pk.lenn(BL.bytes(xs)), G2.lenL(BL.bytes(xs))))

# the trailer for the bytes xs, any count: SPEC's (the CRC-32 and the
# count modulo 2^32)
def HTU(+xs: List<&2, U32>) -> {BL.sink_onto(Gz.trailer(Words.sink_new(), Crc32.list(0, xs), U32.from_nat(Pk.lenn(xs))), []) == List.append(&2, U32, G.le32(G.crc32(BL.bytes(xs))), List.append(&2, U32, G.le32(U32.from_nat(List.length(&2, U32, BL.bytes(xs)))), [])) : List<&2, U32>}:
  -L = List<&2, U32>
  +C = G.crc32(BL.bytes(xs))
  +N = U32.from_nat(Pk.lenn(xs))
  +Z = U32.from_nat(List.length(&2, U32, BL.bytes(xs)))
  Equal.trans(L, BL.sink_onto(Gz.trailer(Words.sink_new(), Crc32.list(0, xs), N), []), G2.L8(Crc32.list(0, xs), N), G2.L8(C, Z), G2.TRL(Crc32.list(0, xs), N),
    Equal.trans(L, G2.L8(Crc32.list(0, xs), N), G2.L8(C, N), G2.L8(C, Z),
      Equal.cong(U32, L, z => G2.L8(z, N), Crc32.list(0, xs), C, Equal.sym(U32, C, Crc32.list(0, xs), G1.CRC(xs))),
      Equal.cong(U32, L, z => G2.L8(C, z), N, Z, Equal.cong(Nat, U32, k => U32.from_nat(k), Pk.lenn(xs), List.length(&2, U32, BL.bytes(xs)), LN(xs)))))

# the member, for a Data copy c of the batches
def GU.u(+level: U32, +c: List<&2, List<&2, U32>>, +fit: {Bt.batches_fit(Lk.up(c)) == True{} : Bool}, +ne: {Nat.is_lt(0n, Bt.batch_count(Lk.up(c))) == True{} : Bool})
    -> G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(Lk.up(c))), Lk.up(c), U32.from_nat(Pk.lenn(R.all_bytes(Lk.up(c))))), BL.bytes(R.all_bytes(Lk.up(c)))>:
  +N = U32.from_nat(Pk.lenn(R.all_bytes(Lk.up(c))))
  +K = Crc32.list(0, R.all_bytes(Lk.up(c)))
  G.One{G.Member{0, {==}, [0, 0, 0, 0], {==}, Gz.pick(U32.is_eq(level, 9), 2, Gz.pick(U32.is_eq(level, 1), 4, 0)), 3, [], {==}, [], {==}, [], {==}, G2.XB(U32.is_eq(level, 9), U32.is_eq(level, 1)), [], {==},
    List.append(&2, U32, R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), K, N), [])),
    G2.HB(level, K, c, N),
    BL.sink_onto(Gz.trailer(Words.sink_new(), K, N), []),
    G2.TAIL(R.stream_bytes(level, Lk.up(c)), BL.sink_onto(Gz.trailer(Words.sink_new(), K, N), []), BL.bytes(R.all_bytes(Lk.up(c))), Cu.CU(level, c, Sm.p2(15n), {==}, fit, ne)),
    HTU(R.all_bytes(Lk.up(c)))}}

# moved along an equation of batch lists (over variables)
def GU.tr(+level: U32, -x: List<&1, List<&2, U32>>, -y: List<&1, List<&2, U32>>, +e: {x == y : List<&1, List<&2, U32>>}, v: G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(x)), x, U32.from_nat(Pk.lenn(R.all_bytes(x)))), BL.bytes(R.all_bytes(x))>) -> G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(y)), y, U32.from_nat(Pk.lenn(R.all_bytes(y)))), BL.bytes(R.all_bytes(y))>:
  %e : G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(_)), _, U32.from_nat(Pk.lenn(R.all_bytes(_)))), BL.bytes(R.all_bytes(_))>
  v

# Exported: law conforms_u64, through a Data copy (Lk.DUP)
def GU(+level: U32, -bs: List<&1, List<&2, U32>>, r: Sigma<&2, &2, List<&2, List<&2, U32>>, c => {Lk.up(c) == bs : List<&1, List<&2, U32>>}>, +fit: {Bt.batches_fit(bs) == True{} : Bool}, +ne: {Nat.is_lt(0n, Bt.batch_count(bs)) == True{} : Bool})
    -> G.Gzip<GR.gz_stream(level, Crc32.list(0, R.all_bytes(bs)), bs, U32.from_nat(Pk.lenn(R.all_bytes(bs)))), BL.bytes(R.all_bytes(bs))>:
  match r:
    case (+c, +ec):
      GU.tr(level, Lk.up(c), bs, ec, GU.u(level, c, Sz.FITc(bs, c, ec, fit), Cu.NEc(bs, c, ec, ne)))
