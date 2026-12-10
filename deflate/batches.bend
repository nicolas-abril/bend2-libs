# Batch layouts, for the size laws (LAWS.bend's stream_size,
# gralha-gzip-frame's size_any and size_u64): predicates over the batches
# roundtrip.bend's stream_bytes compresses. In a file of their own, with no
# laws, so a law file or proof that names them does not import LAWS.bend.
import Base
import ./roundtrip.bend as R
import ../byte-words/lists.bend as BL
import ../proof-kit/packed.bend as Pk

# Every batch fits: at most 15237120 bytes (R.batch_ok, tar's 60 chunks)
# and its U32 count exact (BL.len wraps past 2^32); any number of batches
# and any total size.
def batches_fit(bs: List<&1, List<&2, U32>>) -> Bool:
  match bs:
    case Nil{}:
      True{}
    case Con{+b, t}:
      Bool.and(Bool.and(Nat.is_eq(U32.to_nat(BL.len(b)), Pk.lenn(b)), R.batch_ok(b)), batches_fit(t))

# the number of batches
def batch_count(bs: List<&1, List<&2, U32>>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{b, t}:
      1n+batch_count(t)
