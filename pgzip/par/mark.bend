# The lanes a region starts from: markers for the 32 KiB before it.
# Proved (proof/lnext.bend: MARR, MARKS).
import Base

# the markers 256, 257, ... (what the 32 KiB before a region stand for), two
# to a word: v and v + 1 in word i
def mk_loop(n: Nat, a: Array<U32>, +i: U32, +v: U32) -> Array<U32>:
  match n:
    case 0n:
      a
    case 1n+p:
      mk_loop(p, Array.set(U32, a, i, (v .|. ((v + 1) << 16n) : U32)), (i + 1 : U32), (v + 2 : U32))

# n words of them (16384n: the 32 KiB; the count is an argument so that a
# proof need not run the loop) in an array of 2^(1 + e)
def mk_arr(n: Nat, +e: Nat) -> Array<U32>:
  mk_loop(n, Array.new(U32, 1n+e, 0), 0, 256)
