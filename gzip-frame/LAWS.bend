# gralha-gzip-frame's laws. PROOF.bend proves each with a def of the same
# name; `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ../byte-words/words.bend as Words
import ../deflate/roundtrip.bend as R
import ./roundtrip.bend as GR
import ./gzip.bend as Gz
import ../byte-words/lists.bend as BL

# tar -z / tar x: the stream gralha-deflate's stream law covers (any batch
# layout, each batch at most 60 chunks, the whole at most 1 GiB, each batch
# compressed with the bytes before it as the dictionary and only the last
# final) in its gzip frame (the CRC is not read back, so any value), read
# back by decode
law gzip:
  for level: U32
  for crc: U32
  for bs: List<&1, List<&2, U32>>
  for ok: {R.batches_ok(bs) == True{} : Bool}
  for big: {BL.large(R.all_bytes(bs)) == True{} : Bool}
  {GR.gunzip(GR.gz_stream(level, crc, bs, BL.len(R.all_bytes(bs)))) == BL.bytes(R.all_bytes(bs)) : List<&2, U32>}

# The integrity check's inputs: decode_checked hands back decode's output
# together with the trailer's CRC32 (the little-endian word at n - 8) and
# ISIZE (the one at n - 4), as written, for any input. A caller rejects the
# input when the output's CRC-32 is not that CRC32 or its byte count (mod
# 2^32) is not that ISIZE (tar x does, see bend2-tar-demo's tar_gz_bad).
law checked:
  for a: Array<U32>
  for n: U32
  for b: Array<U32>
  for m: U32
  for isize: U32
  for crc: U32
  for ei: {Words.le32_at(a, (n - 4 : U32)) == (a, isize) : Array<U32> & U32}
  for ec: {Words.le32_at(a, (n - 8 : U32)) == (a, crc) : Array<U32> & U32}
  for ed: {Gz.decode(a, n) == (b, m) : Array<U32> & U32}
  {Gz.decode_checked(a, n) == Gz.Dc{b, m, crc, isize} : Gz.Dc}
