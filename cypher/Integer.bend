import Base
import ./Float64.bend as FL
import ./Word64.bend as W
import ./Ast.bend as A

# Cypher integers: signed 64-bit, two's complement, in one W.W64. An
# operation whose result leaves the range gives None, as does one given a
# value that is not an integer.

def to_w64(value: A.CypherValue) -> Maybe<&2, W.W64>:
  match value:
    case A.cypher_integer{n}:
      Some{n}
    case _:
      None{}

def is_integer(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_integer{_}:
      True{}
    case _:
      False{}

def is_zero(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_integer{n}:
      W.w_is_zero(n)
    case _:
      False{}

def is_negative(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_integer{n}:
      W.i64_is_neg(n)
    case _:
      False{}

# the integer as a U32, when it is in 0 .. 2^32 - 1
def to_u32(value: A.CypherValue) -> Maybe<&2, U32>:
  match value:
    case A.cypher_integer{W.W64{hi, +lo}}:
      Bool.pick(Maybe<&2, U32>, U32.is_zero(hi), Some{lo}, None{})
    case _:
      None{}

def of_w64(n: Maybe<&2, W.W64>) -> Maybe<&2, A.CypherValue>:
  match n:
    case None{}:
      None{}
    case Some{value}:
      Some{A.cypher_integer{value}}

# an operation on two integers
def integer_binary(~op: W.W64 -> W.W64 -> Maybe<&2, W.W64>, left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match left right:
    case A.cypher_integer{a} A.cypher_integer{b}:
      of_w64(op(a, b))
    case _ _:
      None{}

def integer_add(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  integer_binary(~(a => b => W.i64_add_checked(a, b)), left, right)

def integer_sub(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  integer_binary(~(a => b => W.i64_sub_checked(a, b)), left, right)

def integer_mul(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  integer_binary(~(a => b => W.i64_mul_checked(a, b)), left, right)

def quotient(qr: Maybe<&2, W.W128>) -> Maybe<&2, W.W64>:
  match qr:
    case Some{W.W128{q, _}}:
      Some{q}
    case _:
      None{}

def remainder(qr: Maybe<&2, W.W128>) -> Maybe<&2, W.W64>:
  match qr:
    case Some{W.W128{_, r}}:
      Some{r}
    case _:
      None{}

# truncating division and its remainder (None also for a zero divisor)
def integer_div(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  integer_binary(~(a => b => quotient(W.i64_divmod_checked(a, b))), left, right)

def integer_mod(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  integer_binary(~(a => b => remainder(W.i64_divmod_checked(a, b))), left, right)

def integer_pow(base: A.CypherValue, exponent: U32) -> Maybe<&2, A.CypherValue>:
  match base:
    case A.cypher_integer{a}:
      of_w64(W.i64_pow_checked(a, exponent))
    case _:
      None{}

def integer_negate(value: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  integer_sub(A.int(0), value)

def integer_compare(left: A.CypherValue, right: A.CypherValue) -> Maybe<&2, Cmp>:
  match left right:
    case A.cypher_integer{a} A.cypher_integer{b}:
      Some{W.i64_cmp(a, b)}
    case _ _:
      None{}

def integer_to_float(value: A.CypherValue) -> FL.F64:
  match value:
    case A.cypher_integer{+n}:
      FL.from_w64(W.i64_is_neg(n), W.i64_abs(n))
    case _:
      FL.zero(False{})

def integer_show(value: A.CypherValue) -> String:
  match value:
    case A.cypher_integer{n}:
      W.i64_show(n)
    case _:
      ""

# --- Reading: decimal, 0x hexadecimal, 0o octal, with an optional sign ----------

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

# m * base + d, None past 2^64 (u64_of_product: the product fits)
def magnitude_add(product: Maybe<&2, W.W64>, +d: U32) -> Maybe<&2, W.W64>:
  match product:
    case None{}:
      None{}
    case Some{+p}:
      +sum = W.w_add(p, W.W64{0, d})
      Bool.pick(Maybe<&2, W.W64>, W.w_lt(sum, p), None{}, Some{sum})

# None also for a character that is not a digit below base
def magnitude_step(m: W.W64, +base: U32, digit: Maybe<&2, U32>) -> Maybe<&2, W.W64>:
  match digit:
    case None{}:
      None{}
    case Some{+d}:
      Bool.pick(Maybe<&2, W.W64>, U32.is_lt(d, base), magnitude_add(W.u64_of_product(W.mul64(m, W.W64{0, base})), d), None{})

def parse_magnitude_go(text: String, +base: U32, m: Maybe<&2, W.W64>, +saw_digit: Bool) -> Maybe<&2, W.W64>:
  match text:
    case SNil{}:
      Bool.pick(Maybe<&2, W.W64>, saw_digit, m, None{})
    case SCon{head, tail}:
      match m:
        case None{}:
          None{}
        case Some{value}:
          parse_magnitude_go(tail, base, magnitude_step(value, base, digit_value(head)), True{})

def parse_magnitude(text: String) -> Maybe<&2, W.W64>:
  +lower = String.to_lower(String.trim(text))
  Bool.pick(
    Maybe<&2, W.W64>,
    String.starts_with(lower, "0x"),
    parse_magnitude_go(String.drop(lower, 2n), 16, Some{W.W64{0, 0}}, False{}),
    Bool.pick(
      Maybe<&2, W.W64>,
      String.starts_with(lower, "0o"),
      parse_magnitude_go(String.drop(lower, 2n), 8, Some{W.W64{0, 0}}, False{}),
      parse_magnitude_go(lower, 10, Some{W.W64{0, 0}}, False{})
    )
  )

def signed_magnitude(+negative: Bool, m: Maybe<&2, W.W64>) -> Maybe<&2, W.W64>:
  match m:
    case None{}:
      None{}
    case Some{+value}:
      W.i64_signed(negative, value)

def parse_signed_magnitude(text: String, +negative: Bool) -> Maybe<&2, A.CypherValue>:
  of_w64(signed_magnitude(negative, parse_magnitude(text)))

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

law parses_signed_64_boundaries:
  {[
    parse_integer_text("9223372036854775807"),
    parse_integer_text("-9223372036854775808"),
    parse_integer_text("9223372036854775808"),
    parse_integer_text("-9223372036854775809"),
    parse_integer_text("18446744073709551617"),
    parse_integer_text("-12"),
    parse_integer_text("1x"),
    parse_integer_text(""),
  ] == [
    Some{A.i64(2147483647, 4294967295)},
    Some{A.i64(2147483648, 0)},
    None{},
    None{},
    None{},
    Some{A.neg_int(12)},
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
    parse_integer_text("0o8"),
  ] == [
    Some{A.i64(2147483647, 4294967295)},
    Some{A.i64(2147483648, 0)},
    Some{A.i64(2147483647, 4294967295)},
    Some{A.i64(2147483648, 0)},
    None{},
  ] : List<&2, Maybe<&2, A.CypherValue>>}

def parses_wide_radix():
  {==}

law arithmetic_is_checked:
  {[
    integer_add(A.i64(2147483647, 4294967294), A.int(1)),
    integer_add(A.i64(2147483647, 4294967295), A.int(1)),
    integer_sub(A.i64(2147483648, 0), A.neg_int(1)),
    integer_mul(A.i64(1, 0), A.i64(1, 0)),
    integer_mul(A.i64(1, 0), A.int(2)),
    integer_div(A.i64(1, 1), A.int(2)),
    integer_mod(A.neg_int(7), A.int(2)),
    integer_div(A.int(7), A.int(0)),
    integer_negate(A.i64(2147483648, 0)),
    integer_add(A.int(1), A.cypher_string{"1"}),
  ] == [
    Some{A.i64(2147483647, 4294967295)},
    None{},
    Some{A.i64(2147483648, 1)},
    None{},
    Some{A.i64(2, 0)},
    Some{A.int(2147483648)},
    Some{A.neg_int(1)},
    None{},
    None{},
    None{},
  ] : List<&2, Maybe<&2, A.CypherValue>>}

def arithmetic_is_checked():
  {==}

law rendering:
  {[
    integer_show(A.i64(0, 4294967295)),
    integer_show(A.i64(1, 1)),
    integer_show(A.i64(2147483647, 4294967295)),
    integer_show(A.i64(2147483648, 0)),
    integer_show(A.neg_int(5)),
  ] == ["4294967295", "4294967297", "9223372036854775807", "-9223372036854775808", "-5"] : List<&2, String>}

def rendering():
  {==}

law comparison:
  {[
    integer_compare(A.i64(2147483648, 0), A.i64(2147483647, 4294967295)),
    integer_compare(A.neg_int(1), A.int(0)),
    integer_compare(A.int(3), A.int(3)),
  ] == [Some{LT{}}, Some{LT{}}, Some{EQ{}}] : List<&2, Maybe<&2, Cmp>>}

def comparison():
  {==}
