# The CRC-32 of two byte strings in a row from each one's (zlib's
# crc32_combine): c1 x^(8 n2) + c2 over GF(2), mod the CRC's polynomial,
# bit 31 the coefficient of x^0. Proved (proof/lcomb.bend): comb is
# specx.bend's crc_shift(n2, c1) ^ c2, so law crc_combine is about it.
import Base
import ../../crc32/crc32.bend as Crc
import ../../deflate/deflate.bend as D

# c times s^n, s squared at each bit of n
def pow_go(k: Nat, +n: U32, +s: U32, +c: U32, done: Bool) -> U32:
  match k, done:
    case 0n, d:
      c
    case 1n+p, True{}:
      c
    case 1n+p, False{}:
      +m = (n >> 1n : U32)
      pow_go(p, m, Crc.mul(32n, s, s, 0), D.pick(U32.is_eq((n .&. 1 : U32), 1), Crc.mul(32n, s, c, 0), c), U32.is_eq(m, 0))

# Exported
def comb(+c1: U32, +c2: U32, +n2: U32) -> U32:
  (pow_go(32n, n2, 8388608, c1, U32.is_eq(n2, 0)) .^. c2 : U32)
