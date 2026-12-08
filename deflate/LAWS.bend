# gralha-deflate's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ./roundtrip.bend as R
import ../byte-words/lists.bend as BL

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
