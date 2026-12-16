# The semantics of the ordering comparisons <, <=, >, >= on values, written
# from the definition and not from the evaluator: "Formal Semantics of the
# Language Cypher" (Francis et al., arXiv:1802.09984v2), section 6.1, "Value
# Comparisons".
#
# The paper gives two rules:
# - Nulls: [[e * e']] = null if either [[e]] or [[e']] is null, for * in
#   {<, <=, >=, >, =, <>}.
# - Base types: for non-null values of a non-composite type the ordering is
#   implementation-dependent, except that for numbers and strings it is fixed:
#   "their standard interpretation as ordering on numbers, and lexicographic
#   ordering for strings".
# So a value is defined here for: null against anything (null), an integer
# against an integer (the order of the integers), a string against a string
# (the lexicographic order, characters ordered by their codes). Everything
# else is None{}: the paper leaves it to the implementation (booleans, mixed
# types, identifiers) or says nothing (lists, maps, paths). Floats are numbers
# too, but the paper has no NaN and no rule for an integer against a float,
# so they are left undefined here.
#
# a <= b is "a < b or a = b", a > b is "b < a", a >= b is "b <= a".
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Word64.bend as W

# --- integers ---------------------------------------------------------------------
# An integer is a 64-bit two's-complement word, in two halves of 32 bits
# (W.W64{hi, lo}). It is negative when the top bit of hi is set.

def int_negative(hi: U32) -> Bool:
  U32.is_ge(hi, 2147483648)

# a negative integer is below every non-negative one; two integers of the
# same sign are in the order of their words (`below`)
def int_lt.signs(a_negative: Bool, b_negative: Bool, below: Bool) -> Bool:
  match a_negative b_negative:
    case True{} False{}:
      True{}
    case False{} True{}:
      False{}
    case True{} True{}:
      below
    case False{} False{}:
      below

# the order of two words as unsigned numbers: the high halves decide, and
# the low halves when the high ones are the same
def word_lt(+ah: U32, al: U32, +bh: U32, bl: U32) -> Bool:
  Bool.or(U32.is_lt(ah, bh), Bool.and(U32.is_eq(ah, bh), U32.is_lt(al, bl)))

# a < b on integers
def int_lt(a: W.W64, b: W.W64) -> Bool:
  match a b:
    case W.W64{+ah, al} W.W64{+bh, bl}:
      int_lt.signs(int_negative(ah), int_negative(bh), word_lt(ah, al, bh, bl))

# a = b on integers: the same word
def int_eq(a: W.W64, b: W.W64) -> Bool:
  match a b:
    case W.W64{ah, al} W.W64{bh, bl}:
      Bool.and(U32.is_eq(ah, bh), U32.is_eq(al, bl))

# --- strings ----------------------------------------------------------------------

# a < b in the lexicographic order: the empty string is below every other;
# of two non-empty strings the first characters decide (by code), and the
# rest of the strings when the first characters are the same
def str_lt(a: String, b: String) -> Bool:
  match a b:
    case SNil{} SNil{}:
      False{}
    case SNil{} SCon{d, t}:
      True{}
    case SCon{c, s} SNil{}:
      False{}
    case SCon{Chr{+c}, s} SCon{Chr{+d}, t}:
      Bool.or(U32.is_lt(c, d), Bool.and(U32.is_eq(c, d), str_lt(s, t)))

# --- [[e < e']], [[e <= e']], [[e > e']], [[e >= e']] on the operands' values ---

def v_lt(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match a b:
    case A.cypher_null{} _:
      Some{A.cypher_null{}}
    case _ A.cypher_null{}:
      Some{A.cypher_null{}}
    case A.cypher_integer{x} A.cypher_integer{y}:
      Some{A.cypher_bool{int_lt(x, y)}}
    case A.cypher_string{x} A.cypher_string{y}:
      Some{A.cypher_bool{str_lt(x, y)}}
    case _ _:
      None{}

def v_le(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match a b:
    case A.cypher_null{} _:
      Some{A.cypher_null{}}
    case _ A.cypher_null{}:
      Some{A.cypher_null{}}
    case A.cypher_integer{+x} A.cypher_integer{+y}:
      Some{A.cypher_bool{Bool.or(int_lt(x, y), int_eq(x, y))}}
    case A.cypher_string{+x} A.cypher_string{+y}:
      Some{A.cypher_bool{Bool.or(str_lt(x, y), String.eq(x, y))}}
    case _ _:
      None{}

# a > b is b < a
def v_gt(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match a b:
    case A.cypher_null{} _:
      Some{A.cypher_null{}}
    case _ A.cypher_null{}:
      Some{A.cypher_null{}}
    case A.cypher_integer{x} A.cypher_integer{y}:
      Some{A.cypher_bool{int_lt(y, x)}}
    case A.cypher_string{x} A.cypher_string{y}:
      Some{A.cypher_bool{str_lt(y, x)}}
    case _ _:
      None{}

# a >= b is b <= a
def v_ge(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match a b:
    case A.cypher_null{} _:
      Some{A.cypher_null{}}
    case _ A.cypher_null{}:
      Some{A.cypher_null{}}
    case A.cypher_integer{+x} A.cypher_integer{+y}:
      Some{A.cypher_bool{Bool.or(int_lt(y, x), int_eq(y, x))}}
    case A.cypher_string{+x} A.cypher_string{+y}:
      Some{A.cypher_bool{Bool.or(str_lt(y, x), String.eq(y, x))}}
    case _ _:
      None{}
