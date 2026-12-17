import Base
import ./Float64.bend as FL
import ./Word64.bend as W
import ./Ast.bend as A
import ./Integer.bend as I

# The laws of Integer.bend.

# --- Laws --------------------------------------------------------------------

law parses_signed_64_boundaries:
  {[
    I.parse_integer_text("9223372036854775807"),
    I.parse_integer_text("-9223372036854775808"),
    I.parse_integer_text("9223372036854775808"),
    I.parse_integer_text("-9223372036854775809"),
    I.parse_integer_text("18446744073709551617"),
    I.parse_integer_text("-12"),
    I.parse_integer_text("1x"),
    I.parse_integer_text(""),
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
    I.parse_integer_text("0x7FFFFFFFFFFFFFFF"),
    I.parse_integer_text("-0x8000000000000000"),
    I.parse_integer_text("0o777777777777777777777"),
    I.parse_integer_text("-0o1000000000000000000000"),
    I.parse_integer_text("0o8"),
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
    I.integer_add(A.i64(2147483647, 4294967294), A.int(1)),
    I.integer_add(A.i64(2147483647, 4294967295), A.int(1)),
    I.integer_sub(A.i64(2147483648, 0), A.neg_int(1)),
    I.integer_mul(A.i64(1, 0), A.i64(1, 0)),
    I.integer_mul(A.i64(1, 0), A.int(2)),
    I.integer_div(A.i64(1, 1), A.int(2)),
    I.integer_mod(A.neg_int(7), A.int(2)),
    I.integer_div(A.int(7), A.int(0)),
    I.integer_negate(A.i64(2147483648, 0)),
    I.integer_add(A.int(1), A.cypher_string{"1"}),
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
    I.integer_show(A.i64(0, 4294967295)),
    I.integer_show(A.i64(1, 1)),
    I.integer_show(A.i64(2147483647, 4294967295)),
    I.integer_show(A.i64(2147483648, 0)),
    I.integer_show(A.neg_int(5)),
  ] == ["4294967295", "4294967297", "9223372036854775807", "-9223372036854775808", "-5"] : List<&2, String>}

def rendering():
  {==}

law comparison:
  {[
    I.integer_compare(A.i64(2147483648, 0), A.i64(2147483647, 4294967295)),
    I.integer_compare(A.neg_int(1), A.int(0)),
    I.integer_compare(A.int(3), A.int(3)),
  ] == [Some{LT{}}, Some{LT{}}, Some{EQ{}}] : List<&2, Maybe<&2, Cmp>>}

def comparison():
  {==}
