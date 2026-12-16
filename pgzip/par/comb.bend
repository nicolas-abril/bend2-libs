# NOT PROVED YET (PAR-PLAN.md lists what is): nothing outside pgzip may use it.
# The CRC-32 of two byte strings in a row from each one's (zlib's
# crc32_combine): c1 x^(8 n2) + c2 over GF(2), mod the CRC's polynomial,
# bit 31 the coefficient of x^0.
import Base
import ../../deflate/deflate.bend as D

def mul_go(n: Nat, +a: U32, +b: U32, +p: U32) -> U32:
  match n:
    case 0n:
      p
    case 1n+k:
      mul_go(k, (a << 1n : U32), ((b >> 1n) .^. ((0 - (b .&. 1)) .&. 3988292384) : U32), (p .^. ((0 - (a >> 31n)) .&. b) : U32))

def mul(+a: U32, +b: U32) -> U32:
  mul_go(32n, a, b, 0)

# c times s^n, s squared at each bit of n
def pow_go(k: Nat, +n: U32, +s: U32, +c: U32, done: Bool) -> U32:
  match k, done:
    case 0n, d:
      c
    case 1n+p, True{}:
      c
    case 1n+p, False{}:
      +m = (n >> 1n : U32)
      pow_go(p, m, mul(s, s), D.pick(U32.is_eq((n .&. 1 : U32), 1), mul(c, s), c), U32.is_eq(m, 0))

# Exported
def comb(+c1: U32, +c2: U32, +n2: U32) -> U32:
  (pow_go(32n, n2, 8388608, c1, U32.is_eq(n2, 0)) .^. c2 : U32)
