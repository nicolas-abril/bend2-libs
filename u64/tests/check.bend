# U64 arithmetic across the 2^32 and 2^64 boundaries; prints ok, or FAIL
# and the numbers of the failing checks.
import Base
import ../u64.bend as U64

def hl(+x: U64.U64, +h: U32, +l: U32) -> Bool:
  U32.is_eq(U64.high(x), h) && U32.is_eq(U64.low(x), l)

def w(h: U32, l: U32) -> U64.U64:
  U64.U64{h, l}

def checks() -> List<&2, Bool>:
  +m = w(4294967295, 4294967295)
  +big = w(1, 5)
  +four = U64.from_u32(4294967295)
  [ hl(U64.add(four, U64.from_u32(1)), 1, 0)
  , Bool.not(U64.carry(four, U64.from_u32(1)))
  , hl(U64.add(m, U64.from_u32(17)), 0, 16)
  , U64.carry(m, U64.from_u32(17))
  , hl(U64.add(m, m), 4294967295, 4294967294)
  , U64.carry(m, m)
  , hl(U64.add(big, big), 2, 10)
  , hl(U64.add(w(4294967295, 1), w(0, 4294967295)), 0, 0)
  , U64.carry(w(4294967295, 1), w(0, 4294967295))
  , hl(U64.add_u32(four, 1), 1, 0)
  , hl(U64.add_u32(m, 1), 0, 0)
  , hl(U64.add_u32(big, 7), 1, 12)
  , hl(U64.sub(w(1, 0), U64.from_u32(1)), 0, 4294967295)
  , hl(U64.sub(big, w(0, 6)), 0, 4294967295)
  , hl(U64.sub(U64.zero(), U64.from_u32(1)), 4294967295, 4294967295)
  , hl(U64.sub_u32(w(1, 0), 1), 0, 4294967295)
  , hl(U64.sub_u32(U64.zero(), 1), 4294967295, 4294967295)
  , hl(U64.sub_sat(U64.from_u32(3), big), 0, 0)
  , hl(U64.sub_sat(big, U64.from_u32(3)), 1, 2)
  , U64.lt(four, big)
  , Bool.not(U64.lt(big, four))
  , U64.lt(w(1, 4), big)
  , Bool.not(U64.lt(big, big))
  , U64.le(big, big)
  , Bool.not(U64.le(big, w(1, 4)))
  , U64.eq(big, w(1, 5))
  , Bool.not(U64.eq(big, w(2, 5)))
  , U64.is_zero(U64.zero())
  , Bool.not(U64.is_zero(w(1, 0)))
  , U64.is_u32(four)
  , Bool.not(U64.is_u32(big))
  , U32.is_eq(U64.clamp(big, 1048576), 1048576)
  , U32.is_eq(U64.clamp(U64.from_u32(1000), 1048576), 1000)
  , hl(U64.from_nat(U64.up(32n, 1n)), 1, 0)
  , hl(U64.from_nat(Nat.add(U64.up(32n, 65535n), Nat.mul(65535n, 65537n))), 65535, 4294967295)
  , hl(U64.from_nat(12345n), 0, 12345)
  , U32.is_eq(U64.clamp(four, 4294967295), 4294967295)
  ]

def fails(xs: List<&2, Bool>, +i: U32) -> String:
  match xs:
    case Nil{}:
      ""
    case Con{x, rest}:
      match x:
        case True{}:
          fails(rest, (i + 1 : U32))
        case False{}:
          " " ++ U32.show(i) ++ fails(rest, (i + 1 : U32))

def report(ok: Bool, f: String) -> IO(Unit):
  match ok:
    case True{}:
      IO.print("ok")
    case False{}:
      IO.print("FAIL" ++ f)

def main() -> IO(Unit):
  +f = fails(checks(), 0)
  report(String.is_empty(f), f)
