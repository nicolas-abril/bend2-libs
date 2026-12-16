# NOT PROVED YET (PAR-PLAN.md lists what is): nothing outside pgzip may use it.
# The chain's buffer check: a reader's cnt bits (at most 32) read ahead into
# buf are the view's own from bit q = 8 bp - cnt on, so a decode started at
# bit q reads the same stream. A failed check only means the chain goes on
# sequentially.
import Base
import ../../deflate/deflate.bend as D

def cb_hi(r: Array<U32> & U32, +lo: U32, +j: U32, +bp: U32, +n: U32, +buf: U32, +cnt: U32) -> D.Br & Bool:
  (a, hi) = r
  +w = (U32.shrn(lo, U32.to_nat(j)) .|. U32.shln((hi << 1n : U32), U32.to_nat((31 - j : U32))) : U32)
  +m = D.pick(U32.is_lt(cnt, 32), (U32.shln(1, U32.to_nat(cnt)) - 1 : U32), 4294967295)
  (D.Br{a, bp, n, buf, cnt}, U32.is_eq(buf, (w .&. m : U32)) && U32.is_le(cnt, 32))

def cb_lo(r: Array<U32> & U32, +q: U32, +bp: U32, +n: U32, +buf: U32, +cnt: U32) -> D.Br & Bool:
  (a, lo) = r
  cb_hi(Array.get(U32, a, ((q >> 5n) + 1 : U32)), lo, (q .&. 31 : U32), bp, n, buf, cnt)

def bits_check(br: D.Br) -> D.Br & Bool:
  match br:
    case D.Br{a, +bp, +n, +buf, +cnt}:
      +q = ((bp << 3n) - cnt : U32)
      cb_lo(Array.get(U32, a, (q >> 5n : U32)), q, bp, n, buf, cnt)
