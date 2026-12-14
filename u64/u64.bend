# gralha-uint64: 64-bit unsigned integers made of two U32 words, for sizes and
# offsets past 4 GiB (Bend has no 64-bit integer, and its Nat stops at 2^48
# at run time). A value is U64{hi, lo}, worth hi * 2^32 + lo (to_nat). The
# operations are a handful of U32 operations each: add/sub with the carry or
# borrow through the low word, a comparison of the high words then the low.
# Plain Bend, with no IO: proofs import it (LAWS.bend states what it does).
import Base

type U64 is Data:
  U64{hi: U32, lo: U32}

# Meaning
# -------

# v * 2^k: v doubled k times (proof-kit's C4.Nat.up)
def up(k: Nat, v: Nat) -> Nat:
  match k:
    case 0n:
      v
    case 1n+p:
      Nat.double(up(p, v))

# a bit as a Nat
def bit(b: Bool) -> Nat:
  match b:
    case False{}:
      0n
    case True{}:
      1n

# the number a U64 stands for: hi * 2^32 + lo
def to_nat(x: U64) -> Nat:
  match x:
    case U64{hi, lo}:
      Nat.add(up(32n, U32.to_nat(hi)), U32.to_nat(lo))

# Building and taking apart
# -------------------------

def zero() -> U64:
  U64{0, 0}

def from_u32(v: U32) -> U64:
  U64{0, v}

# n >> k: k halvings. (A closed 2^32 divisor would do in one step, but the
# checker counts a closed Nat in unary when it compares two copies, so the
# code never names one.)
def shr(k: Nat, n: Nat) -> Nat:
  match k:
    case 0n:
      n
    case 1n+p:
      shr(p, Nat.div(n, 2n))

# n mod 2^k, a bit at a time
def rem(k: Nat, +n: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+p:
      Nat.add(Nat.mod(n, 2n), Nat.double(rem(p, Nat.div(n, 2n))))

# n mod 2^64: the high word is n >> 32 (mod 2^32), the low n mod 2^32
def from_nat(+n: Nat) -> U64:
  U64{U32.from_nat(shr(32n, n)), U32.from_nat(rem(32n, n))}

def high(x: U64) -> U32:
  match x:
    case U64{hi, lo}:
      hi

def low(x: U64) -> U32:
  match x:
    case U64{hi, lo}:
      lo

# below 2^32 (then low(x) is x)
def is_u32(x: U64) -> Bool:
  match x:
    case U64{hi, lo}:
      U32.is_zero(hi)

def is_zero(x: U64) -> Bool:
  match x:
    case U64{hi, lo}:
      Bool.and(U32.is_zero(hi), U32.is_zero(lo))

# min(x, room) as a U32: how much of a 64-bit count fits a 32-bit room
def clamp(x: U64, +room: U32) -> U32:
  match x:
    case U64{hi, +lo}:
      Bool.pick(U32, U32.is_zero(hi), U32.min(lo, room), room)

# Arithmetic (mod 2^64)
# ---------------------

# x + y mod 2^64 (carry(x, y) says whether it wrapped)
def add(x: U64, y: U64) -> U64:
  match x y:
    case U64{xh, +xl} U64{yh, yl}:
      +s = U32.add(xl, yl)
      U64{U32.add(U32.add(xh, yh), Bool.to_u32(U32.is_lt(s, xl))), s}

# x + v mod 2^64, for a U32 v
def add_u32(x: U64, v: U32) -> U64:
  match x:
    case U64{xh, +xl}:
      +s = U32.add(xl, v)
      U64{U32.add(xh, Bool.to_u32(U32.is_lt(s, xl))), s}

# x - y mod 2^64 (lt(x, y) says whether it wrapped)
def sub(x: U64, y: U64) -> U64:
  match x y:
    case U64{xh, +xl} U64{yh, +yl}:
      U64{U32.sub(U32.sub(xh, yh), Bool.to_u32(U32.is_lt(xl, yl))), U32.sub(xl, yl)}

# x - v mod 2^64, for a U32 v
def sub_u32(x: U64, +v: U32) -> U64:
  match x:
    case U64{xh, +xl}:
      U64{U32.sub(xh, Bool.to_u32(U32.is_lt(xl, v))), U32.sub(xl, v)}

# Comparison
# ----------

# the high words decide, unless they are equal
def lex(c: Cmp, d: Cmp) -> Cmp:
  match c:
    case LT{}:
      LT{}
    case EQ{}:
      d
    case GT{}:
      GT{}

def cmp(x: U64, y: U64) -> Cmp:
  match x y:
    case U64{xh, xl} U64{yh, yl}:
      lex(U32.cmp(xh, yh), U32.cmp(xl, yl))

def lt(x: U64, y: U64) -> Bool:
  Cmp.is_lt(cmp(x, y))

def le(x: U64, y: U64) -> Bool:
  Cmp.is_le(cmp(x, y))

def eq(x: U64, y: U64) -> Bool:
  Cmp.is_eq(cmp(x, y))

# x + y wrapped past 2^64 (the sum came out below x)
def carry(+x: U64, y: U64) -> Bool:
  lt(add(x, y), x)

# x - y, or 0 when y > x
def sub_sat(+x: U64, +y: U64) -> U64:
  Bool.pick(U64, lt(x, y), zero(), sub(x, y))
