# The chain's buffer check (PAR-PLAN.md 3, C, REST). A segment stopped at
# its stop leaves the reader at bit q = 8 pos - cnt of its input window,
# with cnt bits read ahead into buf. Restarting at q (seg.bend's start_at
# at byte q / 8, bit q % 8) is the same decode only if those cnt bits are
# the input's: the check rebuilds start_at's reader, refills it a byte at
# a time to the stopped reader's position, and compares. A failed check
# only means the chain goes on with the stopped state (sequentially), so
# the check never has to succeed: it is complete in practice, and only its
# soundness is proved (proof/rest.bend).
import Base
import ../byte-words/words.bend as Words
import ../deflate/deflate.bend as D

# the refill goes on while fewer than kk bits wait, at most 24 (a byte
# more still fits in 32 bits), inside the input window
def rf_go(+c: U32, +kk: U32, +pos: U32, +n: U32) -> Bool:
  Bool.and(U32.is_lt(c, kk), Bool.and(U32.is_lt(c, 25), U32.is_lt(pos, n)))

# br_ready's byte step (D.bf_step), with need recomputed as rf_go
def rf_nx(st: D.Bf, +kk: U32) -> D.Bf:
  match st:
    case D.Bf{a, pos, n, buf, cnt, need}:
      +c = cnt
      +p = pos
      +m = n
      D.Bf{a, p, m, buf, c, rf_go(c, kk, p, m)}

# a byte at a time while rf_go holds
def rf_loop(fuel: Nat, st: D.Bf, +kk: U32) -> D.Br:
  match fuel, st:
    case 0n, D.Bf{a, pos, n, buf, cnt, need}:
      D.Br{a, pos, n, buf, cnt}
    case 1n+p, D.Bf{a, pos, n, buf, cnt, need}:
      match need:
        case False{}:
          D.Br{a, pos, n, buf, cnt}
        case True{}:
          +pp = pos
          +nn = n
          rf_loop(p, rf_nx(D.bf_step(a, pp, nn, buf, cnt, kk, U32.is_lt(pp, nn)), kk), kk)

# the restart key: byte and bit of q = 8 pos - cnt
def ck_q(+bp: U32, +cnt: U32) -> U32:
  ((bp << 3n) - cnt : U32)

def ck_b(+bp: U32, +cnt: U32) -> U32:
  U32.shrn(ck_q(bp, cnt), 3n)

def ck_j(+bp: U32, +cnt: U32) -> U32:
  U32.and(ck_q(bp, cnt), 7)

# the key is in the window
def ck_in(+bp: U32, +cnt: U32, +n: U32) -> Bool:
  Bool.and(U32.is_lt(ck_j(bp, cnt), 8), U32.is_lt(ck_b(bp, cnt), n))

# start_at's reader at byte b, bit j, refilled toward cnt bits, is the
# stopped reader (pos bp, buf, cnt)
def ck_cmp(r: D.Br, +bp: U32, +buf: U32, +cnt: U32) -> D.Br & Bool:
  match r:
    case D.Br{a, p2, n, b2, c2}:
      +m = n
      +ok = Bool.and(U32.is_eq(p2, bp), Bool.and(U32.is_eq(b2, buf), U32.is_eq(c2, cnt)))
      (D.Br{a, bp, m, buf, cnt}, ok)

def ck_go(r: Array<U32> & U32, +b: U32, +j: U32, +n: U32, +bp: U32, +buf: U32, +cnt: U32) -> D.Br & Bool:
  (a, x) = r
  +c0 = (8 - j : U32)
  ck_cmp(rf_loop(4n, D.Bf{a, (b + 1 : U32), n, U32.shrn(x, U32.to_nat(j)), c0, rf_go(c0, cnt, (b + 1 : U32), n)}, cnt), bp, buf, cnt)

def ck_pre(c: Bool, a: Array<U32>, +bp: U32, +n: U32, +buf: U32, +cnt: U32) -> D.Br & Bool:
  match c:
    case True{}:
      +b = ck_b(bp, cnt)
      ck_go(Words.byte_at(a, b), b, ck_j(bp, cnt), n, bp, buf, cnt)
    case False{}:
      (D.Br{a, bp, n, buf, cnt}, False{})

# Exported: the check on a stopped reader (the reader given back)
def rd_check(br: D.Br) -> D.Br & Bool:
  match br:
    case D.Br{a, bp, n, buf, cnt}:
      +p = bp
      +m = n
      +b = buf
      +c = cnt
      ck_pre(ck_in(p, c, m), a, p, m, b, c)
