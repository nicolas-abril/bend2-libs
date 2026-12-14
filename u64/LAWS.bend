# gralha-uint64's laws, over U64.to_nat (hi * 2^32 + lo) and Nat arithmetic.
# PROOF.bend proves each with a def of the same name; `bend PROOF.bend`
# prints ALL PROOFS CHECK once all of them hold. 2^32 is U64.up(32n, 1n) and
# 2^64 is U64.up(64n, 1n) (U64.up(k, v) = v * 2^k); U64.bit(b) is 0 or 1.
import Base
import ./u64.bend as U64

# Values
# ------

# every U64 is below 2^64
law val:
  for x: U64.U64
  {Nat.is_lt(U64.to_nat(x), U64.up(64n, 1n)) == True{} : Bool}

# two U64s of the same value are the same
law inj:
  for x: U64.U64
  for y: U64.U64
  for h: {U64.to_nat(x) == U64.to_nat(y) : Nat}
  {x == y : U64.U64}

# the value is its high word times 2^32 plus its low word
law split:
  for x: U64.U64
  {U64.to_nat(x) == Nat.add(U64.up(32n, U32.to_nat(U64.high(x))), U32.to_nat(U64.low(x))) : Nat}

law zero:
  {U64.to_nat(U64.zero()) == 0n : Nat}

law from_u32:
  for v: U32
  {U64.to_nat(U64.from_u32(v)) == U32.to_nat(v) : Nat}

# from_nat is n mod 2^64: n itself below 2^64 ...
law from_nat:
  for n: Nat
  for h: {Nat.is_lt(n, U64.up(64n, 1n)) == True{} : Bool}
  {U64.to_nat(U64.from_nat(n)) == n : Nat}

# ... and it inverts to_nat
law from_to:
  for x: U64.U64
  {U64.from_nat(U64.to_nat(x)) == x : U64.U64}

# is_u32: below 2^32
law is_u32:
  for x: U64.U64
  {U64.is_u32(x) == Nat.is_lt(U64.to_nat(x), U64.up(32n, 1n)) : Bool}

# ... and then the low word is the value
law low:
  for x: U64.U64
  for h: {U64.is_u32(x) == True{} : Bool}
  {U32.to_nat(U64.low(x)) == U64.to_nat(x) : Nat}

# clamp is the smaller of the value and a U32 room
law clamp:
  for x: U64.U64
  for room: U32
  {U32.to_nat(U64.clamp(x, room)) == Nat.min(U64.to_nat(x), U32.to_nat(room)) : Nat}

# Comparison
# ----------

law cmp:
  for x: U64.U64
  for y: U64.U64
  {U64.cmp(x, y) == Nat.cmp(U64.to_nat(x), U64.to_nat(y)) : Cmp}

law lt:
  for x: U64.U64
  for y: U64.U64
  {U64.lt(x, y) == Nat.is_lt(U64.to_nat(x), U64.to_nat(y)) : Bool}

law le:
  for x: U64.U64
  for y: U64.U64
  {U64.le(x, y) == Nat.is_le(U64.to_nat(x), U64.to_nat(y)) : Bool}

law eq:
  for x: U64.U64
  for y: U64.U64
  {U64.eq(x, y) == Nat.is_eq(U64.to_nat(x), U64.to_nat(y)) : Bool}

law is_zero:
  for x: U64.U64
  {U64.is_zero(x) == Nat.is_eq(U64.to_nat(x), 0n) : Bool}

# Addition
# --------

# add is the sum less 2^64 when carry says it wrapped
law add_carry:
  for x: U64.U64
  for y: U64.U64
  {Nat.add(U64.to_nat(U64.add(x, y)), U64.up(64n, U64.bit(U64.carry(x, y)))) == Nat.add(U64.to_nat(x), U64.to_nat(y)) : Nat}

# carry: the sum reaches 2^64
law carry:
  for x: U64.U64
  for y: U64.U64
  {U64.carry(x, y) == Bool.not(Nat.is_lt(Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.up(64n, 1n))) : Bool}

# add is the sum mod 2^64
law add_mod:
  for x: U64.U64
  for y: U64.U64
  {U64.to_nat(U64.add(x, y)) == Nat.mod(Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.up(64n, 1n)) : Nat}

# add is the sum when there is no carry ...
law add_nc:
  for x: U64.U64
  for y: U64.U64
  for h: {U64.carry(x, y) == False{} : Bool}
  {U64.to_nat(U64.add(x, y)) == Nat.add(U64.to_nat(x), U64.to_nat(y)) : Nat}

# ... that is, when the sum is below 2^64
law add_fit:
  for x: U64.U64
  for y: U64.U64
  for h: {Nat.is_lt(Nat.add(U64.to_nat(x), U64.to_nat(y)), U64.up(64n, 1n)) == True{} : Bool}
  {U64.to_nat(U64.add(x, y)) == Nat.add(U64.to_nat(x), U64.to_nat(y)) : Nat}

# add_u32 is add of from_u32 (so the add laws hold for it)
law add_u32:
  for x: U64.U64
  for v: U32
  {U64.add_u32(x, v) == U64.add(x, U64.from_u32(v)) : U64.U64}

law add_u32_fit:
  for x: U64.U64
  for v: U32
  for h: {Nat.is_lt(Nat.add(U64.to_nat(x), U32.to_nat(v)), U64.up(64n, 1n)) == True{} : Bool}
  {U64.to_nat(U64.add_u32(x, v)) == Nat.add(U64.to_nat(x), U32.to_nat(v)) : Nat}

# Subtraction
# -----------

# sub is the difference plus 2^64 when y > x
law sub_borrow:
  for x: U64.U64
  for y: U64.U64
  {Nat.add(U64.to_nat(U64.sub(x, y)), U64.to_nat(y)) == Nat.add(U64.to_nat(x), U64.up(64n, U64.bit(U64.lt(x, y)))) : Nat}

# sub is the difference when y <= x
law sub:
  for x: U64.U64
  for y: U64.U64
  for h: {Nat.is_lt(U64.to_nat(x), U64.to_nat(y)) == False{} : Bool}
  {U64.to_nat(U64.sub(x, y)) == Nat.sub(U64.to_nat(x), U64.to_nat(y)) : Nat}

# sub_sat is Nat's (truncating) subtraction
law sub_sat:
  for x: U64.U64
  for y: U64.U64
  {U64.to_nat(U64.sub_sat(x, y)) == Nat.sub(U64.to_nat(x), U64.to_nat(y)) : Nat}

# sub_u32 is sub of from_u32
law sub_u32:
  for x: U64.U64
  for v: U32
  {U64.sub_u32(x, v) == U64.sub(x, U64.from_u32(v)) : U64.U64}

law sub_u32_le:
  for x: U64.U64
  for v: U32
  for h: {Nat.is_lt(U64.to_nat(x), U32.to_nat(v)) == False{} : Bool}
  {U64.to_nat(U64.sub_u32(x, v)) == Nat.sub(U64.to_nat(x), U32.to_nat(v)) : Nat}
