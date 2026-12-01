# gralha-deflate's laws. PROOF.bend proves each with a def of the same name;
# `bend PROOF.bend` prints ALL PROOFS CHECK once all of them hold.
import Base
import ./roundtrip.bend as R

# Inflating what deflate wrote gives the bytes back, at every level, for
# every input of at most 16 MiB.
law roundtrip:
  for level: U32
  for xs: List<&2, U32>
  for ok: {R.small(xs) == True{} : Bool}
  {R.inflate_bytes(R.deflate_bytes(level, xs), R.len(xs)) == R.bytes(xs) : List<&2, U32>}
