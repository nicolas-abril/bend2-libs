import Base
import ./Float64.bend as FL
import ./Ast.bend as A

# Checked signed 64-bit integer primitives.
#
# Values fitting in U32 use the small constructors. Larger values use a
# canonical sign/magnitude pair of U32 limbs. Every arithmetic operation checks
# the signed 64-bit range before constructing a runtime value.

type CypherWideMagnitude is Data:
  cypher_wide_magnitude{high: U32, low: U32}

type CypherIntegerParts is Data:
  cypher_integer_parts{negative: Bool, high: U32, low: U32}

type CypherWideDivision is Data:
  cypher_wide_division{quotient: CypherWideMagnitude, remainder: CypherWideMagnitude}

type CypherWideDivState is Data:
  cypher_wide_div_state{
    dividend: CypherWideMagnitude,
    divisor: CypherWideMagnitude,
    quotient_high: U32,
    quotient_low: U32,
    remainder_high: U32,
    remainder_low: U32,
    bits: U32,
  }

type CypherU32Carry is Data:
  cypher_u32_carry{value: U32, carry: Bool}

type CypherIntegerOrder is Data:
  integer_lt{}
  integer_eq{}
  integer_gt{}

def integer_order_reverse(value: CypherIntegerOrder) -> CypherIntegerOrder:
  match value:
    case integer_lt{}:
      integer_gt{}
    case integer_eq{}:
      integer_eq{}
    case integer_gt{}:
      integer_lt{}

def integer_order_is_lt(value: CypherIntegerOrder) -> Bool:
  match value:
    case integer_lt{}:
      True{}
    case _:
      False{}

def integer_order_is_gt(value: CypherIntegerOrder) -> Bool:
  match value:
    case integer_gt{}:
      True{}
    case _:
      False{}

def integer_order_is_eq(value: CypherIntegerOrder) -> Bool:
  match value:
    case integer_eq{}:
      True{}
    case _:
      False{}

def integer_order_is_gte(value: CypherIntegerOrder) -> Bool:
  Bool.not(integer_order_is_lt(value))

def integer_order_is_lte(value: CypherIntegerOrder) -> Bool:
  Bool.not(integer_order_is_gt(value))

def maybe_fold_wide(A: Data, B: Data, value: Maybe<&2, A>, none: B, some: A -> B) -> B:
  match value:
    case None{}:
      none
    case Some{item}:
      some(item)

def wide_high(value: CypherWideMagnitude) -> U32:
  match value:
    case cypher_wide_magnitude{high, _}:
      high

def wide_low(value: CypherWideMagnitude) -> U32:
  match value:
    case cypher_wide_magnitude{_, low}:
      low

def carry_value(value: CypherU32Carry) -> U32:
  match value:
    case cypher_u32_carry{number, _}:
      number

def carry_flag(value: CypherU32Carry) -> Bool:
  match value:
    case cypher_u32_carry{_, carry}:
      carry

def wide_is_zero(value: CypherWideMagnitude) -> Bool:
  match value:
    case cypher_wide_magnitude{high, low}:
      Bool.and(U32.is_eq(high, 0), U32.is_eq(low, 0))

def wide_compare(left: CypherWideMagnitude, right: CypherWideMagnitude) -> CypherIntegerOrder:
  match left right:
    case cypher_wide_magnitude{+left_high, +left_low} cypher_wide_magnitude{+right_high, +right_low}:
      Bool.pick(
        CypherIntegerOrder,
        U32.is_lt(left_high, right_high),
        integer_lt{},
        Bool.pick(
          CypherIntegerOrder,
          U32.is_gt(left_high, right_high),
          integer_gt{},
          Bool.pick(CypherIntegerOrder, U32.is_lt(left_low, right_low), integer_lt{}, Bool.pick(CypherIntegerOrder, U32.is_gt(left_low, right_low), integer_gt{}, integer_eq{}))
        )
      )

def parts_compare(left: CypherIntegerParts, right: CypherIntegerParts) -> CypherIntegerOrder:
  match left right:
    case cypher_integer_parts{+left_negative, left_high, left_low} cypher_integer_parts{+right_negative, right_high, right_low}:
      +magnitude_order = wide_compare(cypher_wide_magnitude{left_high, left_low}, cypher_wide_magnitude{right_high, right_low})
      Bool.pick(
        CypherIntegerOrder,
        Bool.and(left_negative, Bool.not(right_negative)),
        integer_lt{},
        Bool.pick(
          CypherIntegerOrder,
          Bool.and(Bool.not(left_negative), right_negative),
          integer_gt{},
          Bool.pick(CypherIntegerOrder, Bool.and(left_negative, right_negative), integer_order_reverse(magnitude_order), magnitude_order)
        )
      )

def from_parts(value: CypherIntegerParts) -> A.CypherValue:
  match value:
    case cypher_integer_parts{+negative, +high, +low}:
      Bool.pick(
        A.CypherValue,
        U32.is_eq(high, 0),
        Bool.pick(
          A.CypherValue,
          Bool.and(negative, Bool.not(U32.is_eq(low, 0))),
          A.cypher_negative_integer{low},
          A.cypher_integer{low}
        ),
        A.cypher_wide_integer{negative, high, low}
      )

def from_parts_checked(+value: CypherIntegerParts) -> Maybe<&2, A.CypherValue>:
  match value:
    case cypher_integer_parts{+negative, +high, +low}:
      +valid = Bool.pick(
        Bool,
        negative,
        Bool.or(
          U32.is_lt(high, 2147483648),
          Bool.and(U32.is_eq(high, 2147483648), U32.is_eq(low, 0))
        ),
        Bool.not(U32.is_gt(high, 2147483647))
      )
      Bool.pick(Maybe<&2, A.CypherValue>, valid, Some{from_parts(value)}, None{})

def to_parts(value: A.CypherValue) -> Maybe<&2, CypherIntegerParts>:
  match value:
    case A.cypher_integer{low}:
      Some{cypher_integer_parts{False{}, 0, low}}
    case A.cypher_negative_integer{low}:
      Some{cypher_integer_parts{True{}, 0, low}}
    case A.cypher_wide_integer{negative, high, low}:
      Some{cypher_integer_parts{negative, high, low}}
    case _:
      None{}

def is_integer(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_integer{_}:
      True{}
    case A.cypher_negative_integer{_}:
      True{}
    case A.cypher_wide_integer{_, _, _}:
      True{}
    case _:
      False{}

def parts_are_zero(value: CypherIntegerParts) -> Bool:
  match value:
    case cypher_integer_parts{_, high, low}:
      Bool.and(U32.is_eq(high, 0), U32.is_eq(low, 0))

def is_zero(value: A.CypherValue) -> Bool:
  maybe_fold_wide(CypherIntegerParts, Bool, to_parts(value), False{}, parts_are_zero)

def small_integer_eq(left: A.CypherValue, right: A.CypherValue) -> Bool:
  match left right:
    case A.cypher_integer{a} A.cypher_integer{b}:
      U32.is_eq(a, b)
    case A.cypher_negative_integer{a} A.cypher_negative_integer{b}:
      U32.is_eq(a, b)
    case _ _:
      False{}

def integer_eq_wide_left(left: A.CypherValue, right: A.CypherValue) -> Bool:
  maybe_fold_wide(
    CypherIntegerParts,
    Bool,
    to_parts(left),
    False{},
    a => maybe_fold_wide(CypherIntegerParts, Bool, to_parts(right), False{}, b => integer_order_is_eq(parts_compare(a, b)))
  )

def integer_eq(+left: A.CypherValue, +right: A.CypherValue) -> Bool:
  match left right:
    case A.cypher_wide_integer{_, _, _} _:
      integer_eq_wide_left(left, right)
    case _ A.cypher_wide_integer{_, _, _}:
      integer_eq_wide_left(left, right)
    case _ _:
      small_integer_eq(left, right)

def integer_compare(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, CypherIntegerOrder>:
  maybe_fold_wide(
    CypherIntegerParts,
    Maybe<&2, CypherIntegerOrder>,
    to_parts(left),
    None{},
    a => maybe_fold_wide(CypherIntegerParts, Maybe<&2, CypherIntegerOrder>, to_parts(right), None{}, b => Some{parts_compare(a, b)})
  )

def integer_to_float(value: A.CypherValue) -> FL.F64:
  match value:
    case A.cypher_integer{number}:
      FL.from_u32(number)
    case A.cypher_negative_integer{magnitude}:
      FL.from_w64(True{}, FL.W64{0, magnitude})
    case A.cypher_wide_integer{negative, high, low}:
      FL.from_w64(negative, FL.W64{high, low})
    case _:
      FL.F64{0, 0}

def checked_add_u32(+left: U32, +right: U32) -> Maybe<&2, U32>:
  +sum = U32.add(left, right)
  Bool.pick(Maybe<&2, U32>, U32.is_lt(sum, left), None{}, Some{sum})

def checked_mul_u32(+left: U32, +right: U32) -> Maybe<&2, U32>:
  +product = U32.mul(left, right)
  Bool.pick(
    Maybe<&2, U32>,
    Bool.and(U32.is_ne(left, 0), U32.is_ne(U32.div(product, left), right)),
    None{},
    Some{product}
  )

def u32_add_carry(+left: U32, right: U32) -> CypherU32Carry:
  +sum = U32.add(left, right)
  cypher_u32_carry{sum, U32.is_lt(sum, left)}

def u32_sum3(+left: U32, middle: U32, right: U32) -> CypherWideMagnitude:
  +partial = U32.add(left, middle)
  +first_carry = U32.is_lt(partial, left)
  +low = U32.add(partial, right)
  +second_carry = U32.is_lt(low, partial)
  +high = U32.add(Bool.pick(U32, first_carry, 1, 0), Bool.pick(U32, second_carry, 1, 0))
  cypher_wide_magnitude{high, low}

def u32_mul_wide(+left: U32, +right: U32) -> CypherWideMagnitude:
  +left_low = U32.mod(left, 65536)
  +left_high = U32.div(left, 65536)
  +right_low = U32.mod(right, 65536)
  +right_high = U32.div(right, 65536)
  +p00 = U32.mul(left_low, right_low)
  +cross = u32_sum3(
    U32.div(p00, 65536),
    U32.mul(left_low, right_high),
    U32.mul(left_high, right_low)
  )
  +middle_low = U32.mod(wide_low(cross), 65536)
  +middle_high = U32.add(U32.mul(wide_high(cross), 65536), U32.div(wide_low(cross), 65536))
  +low_base = U32.mul(middle_low, 65536)
  +low = U32.add(low_base, U32.mod(p00, 65536))
  +low_carry = U32.is_lt(low, low_base)
  +high = U32.add(
    U32.add(U32.mul(left_high, right_high), middle_high),
    Bool.pick(U32, low_carry, 1, 0)
  )
  cypher_wide_magnitude{high, low}

def wide_add(left: CypherWideMagnitude, right: CypherWideMagnitude) -> Maybe<&2, CypherWideMagnitude>:
  match left right:
    case cypher_wide_magnitude{+left_high, +left_low} cypher_wide_magnitude{right_high, right_low}:
      +low = U32.add(left_low, right_low)
      +carry = U32.is_lt(low, left_low)
      +partial = U32.add(left_high, right_high)
      +overflow = Bool.or(U32.is_lt(partial, left_high), Bool.and(carry, U32.is_eq(partial, 4294967295)))
      +high = U32.add(partial, Bool.pick(U32, carry, 1, 0))
      Bool.pick(Maybe<&2, CypherWideMagnitude>, overflow, None{}, Some{cypher_wide_magnitude{high, low}})

def wide_sub(left: CypherWideMagnitude, right: CypherWideMagnitude) -> CypherWideMagnitude:
  match left right:
    case cypher_wide_magnitude{left_high, +left_low} cypher_wide_magnitude{right_high, +right_low}:
      +low = U32.sub(left_low, right_low)
      +borrow = U32.is_lt(left_low, right_low)
      +high = U32.sub(U32.sub(left_high, right_high), Bool.pick(U32, borrow, 1, 0))
      cypher_wide_magnitude{high, low}

def wide_mul(left: CypherWideMagnitude, right: CypherWideMagnitude) -> Maybe<&2, CypherWideMagnitude>:
  match left right:
    case cypher_wide_magnitude{+left_high, +left_low} cypher_wide_magnitude{+right_high, +right_low}:
      +p00 = u32_mul_wide(left_low, right_low)
      +p01 = u32_mul_wide(left_low, right_high)
      +p10 = u32_mul_wide(left_high, right_low)
      +p11 = u32_mul_wide(left_high, right_high)
      +middle1 = u32_add_carry(wide_high(p00), wide_low(p01))
      +middle2 = u32_add_carry(carry_value(middle1), wide_low(p10))
      +overflow = Bool.or(
        Bool.or(U32.is_ne(wide_high(p01), 0), U32.is_ne(wide_high(p10), 0)),
        Bool.or(Bool.not(wide_is_zero(p11)), carry_flag(middle2))
      )
      Bool.pick(Maybe<&2, CypherWideMagnitude>, overflow, None{}, Some{cypher_wide_magnitude{carry_value(middle2), wide_low(p00)}})

def checked_wide_high_result(sum: Maybe<&2, U32>, +product: CypherWideMagnitude) -> Maybe<&2, CypherWideMagnitude>:
  match sum:
    case None{}:
      None{}
    case Some{next_high}:
      Some{cypher_wide_magnitude{next_high, wide_low(product)}}

def maybe_fold_wide_high(high: Maybe<&2, U32>, +product: CypherWideMagnitude) -> Maybe<&2, CypherWideMagnitude>:
  match high:
    case None{}:
      None{}
    case Some{value}:
      checked_wide_high_result(checked_add_u32(value, wide_high(product)), product)

def wide_mul_small(value: CypherWideMagnitude, +factor: U32) -> Maybe<&2, CypherWideMagnitude>:
  match value:
    case cypher_wide_magnitude{high, low}:
      +product = u32_mul_wide(low, factor)
      +next_high = checked_mul_u32(high, factor)
      maybe_fold_wide_high(next_high, product)

def wide_add_small(value: CypherWideMagnitude, addend: U32) -> Maybe<&2, CypherWideMagnitude>:
  match value:
    case cypher_wide_magnitude{high, +low}:
      +next_low = U32.add(low, addend)
      +carry = U32.is_lt(next_low, low)
      checked_wide_high_result(checked_add_u32(high, Bool.pick(U32, carry, 1, 0)), cypher_wide_magnitude{0, next_low})

def negate_integer_parts(value: CypherIntegerParts) -> Maybe<&2, A.CypherValue>:
  match value:
    case cypher_integer_parts{negative, high, low}:
      from_parts_checked(cypher_integer_parts{Bool.not(negative), high, low})

def integer_negate(value: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  maybe_fold_wide(CypherIntegerParts, Maybe<&2, A.CypherValue>, to_parts(value), None{}, negate_integer_parts)

def integer_add_same_sign(
  +negative: Bool,
  +left_high: U32,
  +left_low: U32,
  +right_high: U32,
  +right_low: U32
) -> Maybe<&2, A.CypherValue>:
  maybe_fold_wide(
    CypherWideMagnitude,
    Maybe<&2, A.CypherValue>,
    wide_add(cypher_wide_magnitude{left_high, left_low}, cypher_wide_magnitude{right_high, right_low}),
    None{},
    +magnitude => from_parts_checked(cypher_integer_parts{negative, wide_high(magnitude), wide_low(magnitude)})
  )

def integer_add_different_signs(
  +left_negative: Bool,
  +left_high: U32,
  +left_low: U32,
  +right_negative: Bool,
  +right_high: U32,
  +right_low: U32
) -> Maybe<&2, A.CypherValue>:
  +order = wide_compare(cypher_wide_magnitude{left_high, left_low}, cypher_wide_magnitude{right_high, right_low})
  +left_ge = integer_order_is_gte(order)
  +difference = Bool.pick(
    CypherWideMagnitude,
    left_ge,
    wide_sub(cypher_wide_magnitude{left_high, left_low}, cypher_wide_magnitude{right_high, right_low}),
    wide_sub(cypher_wide_magnitude{right_high, right_low}, cypher_wide_magnitude{left_high, left_low})
  )
  +negative = Bool.pick(Bool, left_ge, left_negative, right_negative)
  from_parts_checked(cypher_integer_parts{negative, wide_high(difference), wide_low(difference)})

def integer_add_parts(left: CypherIntegerParts, right: CypherIntegerParts) -> Maybe<&2, A.CypherValue>:
  match left right:
    case cypher_integer_parts{+left_negative, +left_high, +left_low} cypher_integer_parts{+right_negative, +right_high, +right_low}:
      Bool.pick(
        Maybe<&2, A.CypherValue>,
        Bool.not(Bool.xor(left_negative, right_negative)),
        integer_add_same_sign(left_negative, left_high, left_low, right_high, right_low),
        integer_add_different_signs(left_negative, left_high, left_low, right_negative, right_high, right_low)
      )

def integer_add(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  maybe_fold_wide(
    CypherIntegerParts,
    Maybe<&2, A.CypherValue>,
    to_parts(left),
    None{},
    a => maybe_fold_wide(CypherIntegerParts, Maybe<&2, A.CypherValue>, to_parts(right), None{}, b => integer_add_parts(a, b))
  )

def integer_sub_same_sign(
  +left_negative: Bool,
  +left_high: U32,
  +left_low: U32,
  +right_high: U32,
  +right_low: U32
) -> Maybe<&2, A.CypherValue>:
  +order = wide_compare(cypher_wide_magnitude{left_high, left_low}, cypher_wide_magnitude{right_high, right_low})
  +left_ge = integer_order_is_gte(order)
  +difference = Bool.pick(
    CypherWideMagnitude,
    left_ge,
    wide_sub(cypher_wide_magnitude{left_high, left_low}, cypher_wide_magnitude{right_high, right_low}),
    wide_sub(cypher_wide_magnitude{right_high, right_low}, cypher_wide_magnitude{left_high, left_low})
  )
  +negative = Bool.pick(Bool, left_negative, left_ge, Bool.not(left_ge))
  from_parts_checked(cypher_integer_parts{negative, wide_high(difference), wide_low(difference)})

def integer_sub_parts(left: CypherIntegerParts, right: CypherIntegerParts) -> Maybe<&2, A.CypherValue>:
  match left right:
    case cypher_integer_parts{+left_negative, +left_high, +left_low} cypher_integer_parts{+right_negative, +right_high, +right_low}:
      Bool.pick(
        Maybe<&2, A.CypherValue>,
        Bool.xor(left_negative, right_negative),
        integer_add_same_sign(left_negative, left_high, left_low, right_high, right_low),
        integer_sub_same_sign(left_negative, left_high, left_low, right_high, right_low)
      )

def integer_sub(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  maybe_fold_wide(
    CypherIntegerParts,
    Maybe<&2, A.CypherValue>,
    to_parts(left),
    None{},
    a => maybe_fold_wide(CypherIntegerParts, Maybe<&2, A.CypherValue>, to_parts(right), None{}, b => integer_sub_parts(a, b))
  )

def integer_mul_parts(left: CypherIntegerParts, right: CypherIntegerParts) -> Maybe<&2, A.CypherValue>:
  match left right:
    case cypher_integer_parts{left_negative, left_high, left_low} cypher_integer_parts{right_negative, right_high, right_low}:
      maybe_fold_wide(
        CypherWideMagnitude,
        Maybe<&2, A.CypherValue>,
        wide_mul(cypher_wide_magnitude{left_high, left_low}, cypher_wide_magnitude{right_high, right_low}),
        None{},
        +magnitude => from_parts_checked(cypher_integer_parts{Bool.xor(left_negative, right_negative), wide_high(magnitude), wide_low(magnitude)})
      )

def integer_mul(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  maybe_fold_wide(
    CypherIntegerParts,
    Maybe<&2, A.CypherValue>,
    to_parts(left),
    None{},
    a => maybe_fold_wide(CypherIntegerParts, Maybe<&2, A.CypherValue>, to_parts(right), None{}, b => integer_mul_parts(a, b))
  )

def u32_pow2_go(+fuel: Nat, +index: U32, +acc: U32) -> U32:
  match fuel:
    case 0n:
      acc
    case 1n+next_fuel:
      match index:
        case 0:
          acc
        case _:
          u32_pow2_go(next_fuel, U32.sub(index, 1), U32.mul(acc, 2))

def u32_pow2(index: U32) -> U32:
  u32_pow2_go(32n, index, 1)

def u32_bit_get(value: U32, index: U32) -> U32:
  U32.mod(U32.div(value, u32_pow2(index)), 2)

def wide_bit(value: CypherWideMagnitude, +index: U32) -> U32:
  match value:
    case cypher_wide_magnitude{+high, +low}:
      Bool.pick(U32, U32.is_lt(index, 32), u32_bit_get(low, index), u32_bit_get(high, U32.sub(index, 32)))

def wide_set_bit(value: CypherWideMagnitude, +index: U32) -> CypherWideMagnitude:
  match value:
    case cypher_wide_magnitude{+high, +low}:
      Bool.pick(
        CypherWideMagnitude,
        U32.is_lt(index, 32),
        cypher_wide_magnitude{high, U32.add(low, u32_pow2(index))},
        cypher_wide_magnitude{U32.add(high, u32_pow2(U32.sub(index, 32))), low}
      )

def wide_div_step(state: CypherWideDivState) -> CypherWideDivState:
  match state:
    case cypher_wide_div_state{+dividend, +divisor, +quotient_high, +quotient_low, +remainder_high, +remainder_low, +bits}:
      +index = U32.sub(bits, 1)
      +bit = wide_bit(dividend, index)
      +next_low = U32.add(U32.mul(remainder_low, 2), bit)
      +next_high = U32.add(U32.mul(remainder_high, 2), U32.div(remainder_low, 2147483648))
      +remainder : CypherWideMagnitude = cypher_wide_magnitude{next_high, next_low}
      +take = integer_order_is_gte(wide_compare(remainder, divisor))
      +reduced = Bool.pick(CypherWideMagnitude, take, wide_sub(remainder, divisor), remainder)
      +quotient = Bool.pick(CypherWideMagnitude, take, wide_set_bit(cypher_wide_magnitude{quotient_high, quotient_low}, index), cypher_wide_magnitude{quotient_high, quotient_low})
      cypher_wide_div_state{dividend, divisor, wide_high(quotient), wide_low(quotient), wide_high(reduced), wide_low(reduced), U32.sub(bits, 1)}

def wide_div_go(+fuel: Nat, +state: CypherWideDivState) -> Maybe<&2, CypherWideDivision>:
  match fuel:
    case 0n:
      None{}
    case 1n+next_fuel:
      match state:
        case cypher_wide_div_state{dividend, divisor, quotient_high, quotient_low, remainder_high, remainder_low, bits}:
          match bits:
            case 0:
              Some{cypher_wide_division{cypher_wide_magnitude{quotient_high, quotient_low}, cypher_wide_magnitude{remainder_high, remainder_low}}}
            case _:
              wide_div_go(next_fuel, wide_div_step(state))

def wide_div_magnitude(dividend: CypherWideMagnitude, +divisor: CypherWideMagnitude) -> Maybe<&2, CypherWideDivision>:
  match divisor:
    case cypher_wide_magnitude{high, low}:
      Bool.pick(
        Maybe<&2, CypherWideDivision>,
        Bool.and(U32.is_eq(high, 0), U32.is_eq(low, 0)),
        None{},
        wide_div_go(65n, cypher_wide_div_state{dividend, divisor, 0, 0, 0, 0, 64})
      )

def integer_div_result(
  division: Maybe<&2, CypherWideDivision>,
  +left_negative: Bool,
  +right_negative: Bool
) -> Maybe<&2, A.CypherValue>:
  match division:
    case None{}:
      None{}
    case Some{cypher_wide_division{+quotient, _}}:
      from_parts_checked(cypher_integer_parts{Bool.xor(left_negative, right_negative), wide_high(quotient), wide_low(quotient)})

def integer_div_parts(left: CypherIntegerParts, right: CypherIntegerParts) -> Maybe<&2, A.CypherValue>:
  match left right:
    case cypher_integer_parts{left_negative, left_high, left_low} cypher_integer_parts{right_negative, right_high, right_low}:
      integer_div_result(wide_div_magnitude(cypher_wide_magnitude{left_high, left_low}, cypher_wide_magnitude{right_high, right_low}), left_negative, right_negative)

def integer_div(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  maybe_fold_wide(
    CypherIntegerParts,
    Maybe<&2, A.CypherValue>,
    to_parts(left),
    None{},
    a => maybe_fold_wide(CypherIntegerParts, Maybe<&2, A.CypherValue>, to_parts(right), None{}, b => integer_div_parts(a, b))
  )

def integer_mod_result(
  division: Maybe<&2, CypherWideDivision>,
  +left_negative: Bool
) -> Maybe<&2, A.CypherValue>:
  match division:
    case None{}:
      None{}
    case Some{cypher_wide_division{_, +remainder}}:
      from_parts_checked(cypher_integer_parts{left_negative, wide_high(remainder), wide_low(remainder)})

def integer_mod_parts(left: CypherIntegerParts, right: CypherIntegerParts) -> Maybe<&2, A.CypherValue>:
  match left right:
    case cypher_integer_parts{left_negative, left_high, left_low} cypher_integer_parts{_, right_high, right_low}:
      integer_mod_result(wide_div_magnitude(cypher_wide_magnitude{left_high, left_low}, cypher_wide_magnitude{right_high, right_low}), left_negative)

def integer_mod(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  maybe_fold_wide(
    CypherIntegerParts,
    Maybe<&2, A.CypherValue>,
    to_parts(left),
    None{},
    a => maybe_fold_wide(CypherIntegerParts, Maybe<&2, A.CypherValue>, to_parts(right), None{}, b => integer_mod_parts(a, b))
  )

def wide_pow_go(
  +fuel: Nat,
  +exponent: U32,
  +base: CypherWideMagnitude,
  +acc: Maybe<&2, CypherWideMagnitude>
) -> Maybe<&2, CypherWideMagnitude>:
  match fuel:
    case 0n:
      None{}
    case 1n+next_fuel:
      match exponent:
        case 0:
          acc
        case _:
          match acc:
            case None{}:
              None{}
            case Some{value}:
              # even: square the base; odd: multiply it in (the picks choose data,
              # so the loop goes on once)
              +even = U32.is_eq(U32.mod(exponent, 2), 0)
              maybe_fold_wide(
                CypherWideMagnitude,
                Maybe<&2, CypherWideMagnitude>,
                Bool.pick(Maybe<&2, CypherWideMagnitude>, even, wide_mul(base, base), wide_mul(value, base)),
                None{},
                +x => wide_pow_go(
                  next_fuel,
                  Bool.pick(U32, even, U32.div(exponent, 2), U32.sub(exponent, 1)),
                  Bool.pick(CypherWideMagnitude, even, x, base),
                  Some{Bool.pick(CypherWideMagnitude, even, value, x)}
                )
              )

def integer_pow_magnitude(
  magnitude: Maybe<&2, CypherWideMagnitude>,
  +negative: Bool,
  +exponent: U32
) -> Maybe<&2, A.CypherValue>:
  match magnitude:
    case None{}:
      None{}
    case Some{+value}:
      from_parts_checked(cypher_integer_parts{Bool.and(negative, U32.is_eq(U32.mod(exponent, 2), 1)), wide_high(value), wide_low(value)})

def integer_pow_parts(value: CypherIntegerParts, +exponent: U32) -> Maybe<&2, A.CypherValue>:
  match value:
    case cypher_integer_parts{negative, high, low}:
      integer_pow_magnitude(wide_pow_go(65n, exponent, cypher_wide_magnitude{high, low}, Some{cypher_wide_magnitude{0, 1}}), negative, exponent)

def integer_pow(base: A.CypherValue, exponent: U32) -> Maybe<&2, A.CypherValue>:
  maybe_fold_wide(CypherIntegerParts, Maybe<&2, A.CypherValue>, to_parts(base), None{}, value => integer_pow_parts(value, exponent))

def wide_div_ten(value: CypherWideMagnitude) -> CypherWideDivision:
  match value:
    case cypher_wide_magnitude{+high, +low}:
      +high_quotient = U32.div(high, 10)
      +high_remainder = U32.mod(high, 10)
      +partial = U32.add(low, U32.mul(high_remainder, 6))
      +carry = U32.is_lt(partial, low)
      +low_quotient = Bool.pick(
        U32,
        carry,
        U32.add(
          U32.mul(high_remainder, 429496729),
          U32.add(429496729, U32.div(U32.add(6, partial), 10))
        ),
        U32.add(U32.mul(high_remainder, 429496729), U32.div(partial, 10))
      )
      +remainder = Bool.pick(U32, carry, U32.mod(U32.add(6, partial), 10), U32.mod(partial, 10))
      cypher_wide_division{cypher_wide_magnitude{high_quotient, low_quotient}, cypher_wide_magnitude{0, remainder}}

def wide_division_quotient(value: CypherWideDivision) -> CypherWideMagnitude:
  match value:
    case cypher_wide_division{quotient, _}:
      quotient

def wide_division_remainder(value: CypherWideDivision) -> CypherWideMagnitude:
  match value:
    case cypher_wide_division{_, remainder}:
      remainder

def decimal_digit(value: U32) -> Char:
  Char.from_u32(U32.add(48, value))

def string_reverse_go(text: String, +acc: String) -> String:
  match text:
    case SNil{}:
      acc
    case SCon{head, tail}:
      string_reverse_go(tail, SCon{head, acc})

def string_reverse(text: String) -> String:
  string_reverse_go(text, SNil{})

def wide_show_finished(+acc: String) -> String:
  match acc:
    case SNil{}:
      "0"
    case _:
      acc

def wide_show_go(
  +fuel: Nat,
  +value: CypherWideMagnitude,
  +acc: String
) -> String:
  match fuel:
    case 0n:
      ""
    case 1n+next_fuel:
      +division = wide_div_ten(value)
      +digit = decimal_digit(wide_low(wide_division_remainder(division)))
      Bool.pick(
        String,
        wide_is_zero(value),
        wide_show_finished(acc),
        wide_show_go(next_fuel, wide_division_quotient(division), SCon{digit, acc})
      )

def integer_show(value: A.CypherValue) -> String:
  match value:
    case A.cypher_integer{number}:
      U32.show(number)
    case A.cypher_negative_integer{magnitude}:
      "-" ++ U32.show(magnitude)
    case A.cypher_wide_integer{negative, high, low}:
      +magnitude = wide_show_go(21n, cypher_wide_magnitude{high, low}, SNil{})
      Bool.pick(String, negative, "-" ++ magnitude, magnitude)
    case _:
      ""

def digit_value(char_value: Char) -> Maybe<&2, U32>:
  +code = Char.to_u32(char_value)
  Bool.pick(
    Maybe<&2, U32>,
    Bool.and(U32.is_ge(code, 48), Bool.not(U32.is_gt(code, 57))),
    Some{U32.sub(code, 48)},
    Bool.pick(
      Maybe<&2, U32>,
      Bool.and(U32.is_ge(code, 65), Bool.not(U32.is_gt(code, 70))),
      Some{U32.sub(code, 55)},
      Bool.pick(Maybe<&2, U32>, Bool.and(U32.is_ge(code, 97), Bool.not(U32.is_gt(code, 102))), Some{U32.sub(code, 87)}, None{})
    )
  )

def parse_magnitude_go(
  +fuel: Nat,
  +text: String,
  +base: U32,
  +high: U32,
  +low: U32,
  +saw_digit: Bool
) -> Maybe<&2, CypherWideMagnitude>:
  match fuel:
    case 0n:
      None{}
    case 1n+next_fuel:
      match text:
        case SNil{}:
          Bool.pick(Maybe<&2, CypherWideMagnitude>, saw_digit, Some{cypher_wide_magnitude{high, low}}, None{})
        case SCon{head, tail}:
          maybe_fold_wide(
            U32,
            Maybe<&2, CypherWideMagnitude>,
            digit_value(head),
            None{},
            +value => Bool.pick(
              Maybe<&2, CypherWideMagnitude>,
              U32.is_lt(value, base),
              maybe_fold_wide(
                CypherWideMagnitude,
                Maybe<&2, CypherWideMagnitude>,
                wide_mul_small(cypher_wide_magnitude{high, low}, base),
                None{},
                multiplied => maybe_fold_wide(
                  CypherWideMagnitude,
                  Maybe<&2, CypherWideMagnitude>,
                  wide_add_small(multiplied, value),
                  None{},
                  +next => parse_magnitude_go(next_fuel, tail, base, wide_high(next), wide_low(next), True{})
                )
              ),
              None{}
            )
          )

def parse_magnitude(text: String) -> Maybe<&2, CypherWideMagnitude>:
  +lower = String.to_lower(String.trim(text))
  Bool.pick(
    Maybe<&2, CypherWideMagnitude>,
    String.starts_with(lower, "0x"),
    parse_magnitude_go(256n, String.drop(lower, 2n), 16, 0, 0, False{}),
    Bool.pick(
      Maybe<&2, CypherWideMagnitude>,
      String.starts_with(lower, "0o"),
      parse_magnitude_go(256n, String.drop(lower, 2n), 8, 0, 0, False{}),
      parse_magnitude_go(256n, lower, 10, 0, 0, False{})
    )
  )

def parse_signed_magnitude(text: String, negative: Bool) -> Maybe<&2, A.CypherValue>:
  maybe_fold_wide(
    CypherWideMagnitude,
    Maybe<&2, A.CypherValue>,
    parse_magnitude(text),
    None{},
    +magnitude => from_parts_checked(cypher_integer_parts{negative, wide_high(magnitude), wide_low(magnitude)})
  )

def parse_integer_text(+text: String) -> Maybe<&2, A.CypherValue>:
  +trimmed = String.trim(text)
  Bool.pick(
    Maybe<&2, A.CypherValue>,
    String.starts_with(trimmed, "-"),
    parse_signed_magnitude(String.drop(trimmed, 1n), True{}),
    Bool.pick(
      Maybe<&2, A.CypherValue>,
      String.starts_with(trimmed, "+"),
      parse_signed_magnitude(String.drop(trimmed, 1n), False{}),
      parse_signed_magnitude(trimmed, False{})
    )
  )

# --- Laws --------------------------------------------------------------------

law u32_multiply_small_limbs:
  {u32_mul_wide(65535, 10) == cypher_wide_magnitude{0, 655350} : CypherWideMagnitude}

def u32_multiply_small_limbs():
  {==}

law maximal_u32_limb_split:
  {[
    U32.div(4294967295, 65536),
    U32.mod(4294967295, 65536),
    wide_high(u32_sum3(10, 0, 655350)),
  ] == [65535, 65535, 0] : List<&2, U32>}

def maximal_u32_limb_split():
  {==}

law u32_multiply_near_maximum:
  {[
    u32_mul_wide(4294967293, 10),
    u32_mul_wide(4294967294, 10),
    u32_mul_wide(4294967295, 10),
  ] == [
    cypher_wide_magnitude{9, 4294967266},
    cypher_wide_magnitude{9, 4294967276},
    cypher_wide_magnitude{9, 4294967286},
  ] : List<&2, CypherWideMagnitude>}

def u32_multiply_near_maximum():
  {==}

law parses_signed_64_boundaries:
  {[
    parse_integer_text("9223372036854775807"),
    parse_integer_text("-9223372036854775808"),
    parse_integer_text("9223372036854775808"),
    parse_integer_text("-9223372036854775809"),
  ] == [
    Some{A.cypher_wide_integer{False{}, 2147483647, 4294967295}},
    Some{A.cypher_wide_integer{True{}, 2147483648, 0}},
    None{},
    None{},
  ] : List<&2, Maybe<&2, A.CypherValue>>}

def parses_signed_64_boundaries():
  {==}

law parses_wide_radix:
  {[
    parse_integer_text("0x7FFFFFFFFFFFFFFF"),
    parse_integer_text("-0x8000000000000000"),
    parse_integer_text("0o777777777777777777777"),
    parse_integer_text("-0o1000000000000000000000"),
  ] == [
    Some{A.cypher_wide_integer{False{}, 2147483647, 4294967295}},
    Some{A.cypher_wide_integer{True{}, 2147483648, 0}},
    Some{A.cypher_wide_integer{False{}, 2147483647, 4294967295}},
    Some{A.cypher_wide_integer{True{}, 2147483648, 0}},
  ] : List<&2, Maybe<&2, A.CypherValue>>}

def parses_wide_radix():
  {==}

law wide_arithmetic_is_checked:
  {[
    integer_add(A.cypher_wide_integer{False{}, 2147483647, 4294967294}, A.cypher_integer{1}),
    integer_add(A.cypher_wide_integer{False{}, 2147483647, 4294967295}, A.cypher_integer{1}),
    integer_sub(A.cypher_wide_integer{True{}, 2147483648, 0}, A.cypher_negative_integer{1}),
    integer_mul(A.cypher_wide_integer{False{}, 1, 0}, A.cypher_wide_integer{False{}, 1, 0}),
    integer_mul(A.cypher_wide_integer{False{}, 1, 0}, A.cypher_integer{2}),
  ] == [
    Some{A.cypher_wide_integer{False{}, 2147483647, 4294967295}},
    None{},
    Some{A.cypher_wide_integer{True{}, 2147483647, 4294967295}},
    None{},
    Some{A.cypher_wide_integer{False{}, 2, 0}},
  ] : List<&2, Maybe<&2, A.CypherValue>>}

def wide_arithmetic_is_checked():
  {==}

law wide_division:
  {integer_div(
    A.cypher_wide_integer{False{}, 1, 1},
    A.cypher_integer{2}
  ) == Some{A.cypher_integer{2147483648}} : Maybe<&2, A.CypherValue>}

def wide_division():
  {==}

law wide_minimum_negate_is_overflow:
  {integer_negate(
    A.cypher_wide_integer{True{}, 2147483648, 0}
  ) == None{} : Maybe<&2, A.CypherValue>}

def wide_minimum_negate_is_overflow():
  {==}

law wide_decimal_division:
  {[
    wide_div_ten(cypher_wide_magnitude{1, 1}),
    wide_div_ten(cypher_wide_magnitude{1, 0}),
  ] == [
    cypher_wide_division{cypher_wide_magnitude{0, 429496729}, cypher_wide_magnitude{0, 7}},
    cypher_wide_division{cypher_wide_magnitude{0, 429496729}, cypher_wide_magnitude{0, 6}},
  ] : List<&2, CypherWideDivision>}

def wide_decimal_division():
  {==}

law wide_decimal_division_maximum:
  {wide_div_ten(cypher_wide_magnitude{2147483647, 4294967295}) == cypher_wide_division{
    cypher_wide_magnitude{214748364, 3435973836},
    cypher_wide_magnitude{0, 7},
  } : CypherWideDivision}

def wide_decimal_division_maximum():
  {==}

law wide_decimal_division_second_step:
  {wide_div_ten(cypher_wide_magnitude{214748364, 3435973836}) == cypher_wide_division{
    cypher_wide_magnitude{21474836, 2061584302},
    cypher_wide_magnitude{0, 0},
  } : CypherWideDivision}

def wide_decimal_division_second_step():
  {==}

law string_reversal:
  {string_reverse("abc") == "cba" : String}

def string_reversal():
  {==}

law wide_rendering_small:
  {[
    integer_show(A.cypher_wide_integer{False{}, 1, 0}),
    integer_show(A.cypher_wide_integer{False{}, 1, 1}),
  ] == ["4294967296", "4294967297"] : List<&2, String>}

def wide_rendering_small():
  {==}

law wide_rendering:
  {[
    integer_show(A.cypher_wide_integer{False{}, 2147483647, 4294967295}),
    integer_show(A.cypher_wide_integer{True{}, 2147483648, 0}),
  ] == ["9223372036854775807", "-9223372036854775808"] : List<&2, String>}

def wide_rendering():
  {==}

law wide_comparison:
  {integer_compare(A.cypher_wide_integer{True{}, 2147483648, 0}, A.cypher_wide_integer{False{}, 2147483647, 4294967295}) == Some{integer_lt{}} : Maybe<&2, CypherIntegerOrder>}

def wide_comparison():
  {==}
