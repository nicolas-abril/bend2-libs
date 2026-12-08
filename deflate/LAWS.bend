# gralha-deflate's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ./roundtrip.bend as R
import ../byte-words/lists.bend as BL
import ./deflate.bend as D
import ../proof-kit/array.bend as Arr
import ../proof-kit/packed.bend as Pk
import ../proof-kit/lists.bend as Lk

# Inflating what deflate wrote gives the bytes back, at every level, for
# every input of at most 16 MiB.
law roundtrip:
  for level: U32
  for xs: List<&2, U32>
  for ok: {BL.small(xs) == True{} : Bool}
  {R.inflate_bytes(R.deflate_bytes(level, xs), BL.len(xs)) == BL.bytes(xs) : List<&2, U32>}

# What tar does (gralha-gzip-frame's gzip law frames the same stream):
# any batch layout (each batch at most 60 chunks, the whole at
# most 1 GiB), each batch compressed with the bytes before it as the
# dictionary and only the last final, read back by one inflate over the
# whole stream.
law stream:
  for level: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {BL.large(R.all_bytes(bs)) == True{} : Bool}
  {R.inflate_stream(R.stream_bytes(level, bs), BL.len(R.all_bytes(bs))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}

# compress reads only the bytes it is given, not how deeply they are
# packed: a batch of dict + n bytes (rs: the dictionary's then the new
# ones, most recent first; dict + n <= 2^24) packed into a tree of depth d1
# or of depth d2, each with room for the bytes and 16 more (2 + d < 31),
# compresses to the same parts, at every level and final flag
law compress_depth:
  for level: U32
  for final: Bool
  for rs: List<&2, U32>
  for dict: U32
  for n: U32
  for d1: Nat
  for d2: Nat
  for hd1: {Nat.is_lt(2n+d1, 31n) == True{} : Bool}
  for hd2: {Nat.is_lt(2n+d2, 31n) == True{} : Bool}
  for hl: {Nat.add(U32.to_nat(dict), U32.to_nat(n)) == Pk.lenn(rs) : Nat}
  for hn: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}
  for room1: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(d1)) == True{} : Bool}
  for room2: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(d2)) == True{} : Bool}
  {D.compress(Arr.AR.toArr(Pk.packr(d1, rs)), dict, n, level, final) == D.compress(Arr.AR.toArr(Pk.packr(d2, rs)), dict, n, level, final) : D.Parts}

# A batch of at most 15237120 new bytes (60 chunks of 253952), packed as in
# compress_depth, compresses to fewer than 64 parts at every level (one
# at level 0, one per chunk above)
law compress_parts:
  for level: U32
  for final: Bool
  for rs: List<&2, U32>
  for dict: U32
  for n: U32
  for d: Nat
  for hd: {Nat.is_lt(2n+d, 31n) == True{} : Bool}
  for hl: {Nat.add(U32.to_nat(dict), U32.to_nat(n)) == Pk.lenn(rs) : Nat}
  for hn: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}
  for room: {Nat.is_lt(Nat.add(Pk.lenn(rs), 16n), Lk.Bd(d)) == True{} : Bool}
  for small: {U32.is_le(n, 15237120) == True{} : Bool}
  {Nat.is_lt(R.parts_count(D.parts_list(D.compress(Arr.AR.toArr(Pk.packr(d, rs)), dict, n, level, final), [])), 64n) == True{} : Bool}

# The stream's bytes, batch by batch: those of a stream of two or more
# batches (b, then c and the rest u; h: every byte before b, most recent
# first) are b's parts' bytes (b compressed with the last 32 KiB of h as
# its dictionary, not final), then the bytes of the stream from c on, with
# b's bytes pushed onto h
law stream_cons:
  for level: U32
  for b: List<&2, U32>
  for c: List<&2, U32>
  for -u: List<&1, List<&2, U32>>
  for h: List<&2, U32>
  {Lk.catb(R.stream_parts(level, Con{b, Con{c, u}}, h, []), []) == Lk.lapp(Lk.catb(D.parts_list(R.batch_parts(level, R.carry(h), b, False{}), []), []), Lk.catb(R.stream_parts(level, Con{c, u}, R.push_bytes(b, h), []), [])) : List<&2, U32>}
