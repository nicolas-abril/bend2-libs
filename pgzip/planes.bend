# The two byte planes of a decode after markers (pair.bend). Marker 256 + k
# (k below 32768, so k = 256 q + r with q below 128) is the bytes
# (pl1(k), pl2(k)): r, and q moved to the other half of the byte range
# from r (128 + q when r is below 128, else q). The two always differ, so
# equal planes mean a byte, and pidx gives k back
# (proof/planes.bend).
import Base

def pl1(+k: U32) -> U32:
  U32.mod(k, 256)

def pl2s(c: Bool, +q: U32) -> U32:
  match c:
    case True{}:
      (128 + q : U32)
    case False{}:
      q

def pl2(+k: U32) -> U32:
  pl2s(U32.is_lt(U32.mod(k, 256), 128), U32.div(k, 256))

def pq(c: Bool, +b2: U32) -> U32:
  match c:
    case True{}:
      (b2 - 128 : U32)
    case False{}:
      b2

# the marker index of different planes b1, b2
def pidx(+b1: U32, +b2: U32) -> U32:
  ((pq(U32.is_lt(b1, 128), b2) * 256) + b1 : U32)
