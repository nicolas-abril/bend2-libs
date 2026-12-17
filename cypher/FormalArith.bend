# The meaning of +, -, *, /, %, ^ and of unary + and - on values. Sources:
# openCypher 9, "Mathematical operators" and the string and list operators +;
# the TCK (Mathematical, Null, List4, Temporal8); Neo4j's manual where they say
# nothing (it is named below). The arithmetic is that of 64-bit integers
# (Word64.bend) and of IEEE 754 doubles (Float64.bend).
#
# A null operand gives null. Operands of other types than those below are a
# TypeError.
#
# Undefined: + on byte strings (no source has them). What durations and
# temporal values add up to (Temporal8, the date-time CIP) is still the
# evaluator's own calendar arithmetic, Temporal.bend.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Word64.bend as W
import ./Float64.bend as FL
import ./Integer.bend as I
import ./Temporal.bend as T
import ./Outcome.bend as O

type Arithmetic is Data:
  plus{}
  minus{}
  times{}
  divide{}
  modulo{}
  power{}

# an integer result, which must have 64 bits (Neo4j: an ArithmeticError)
def fits(n: Maybe<&2, W.W64>) -> O.Outcome:
  match n:
    case None{}:
      O.fails{"ArithmeticError"}
    case Some{x}:
      O.gives{A.cypher_integer{x}}

# division truncates and % has the sign of the dividend; by zero, they are an
# ArithmeticError (Neo4j)
def by(divisor: W.W64, result: Maybe<&2, W.W64>) -> O.Outcome:
  Bool.pick(O.Outcome, W.w_is_zero(divisor), O.fails{"ArithmeticError"}, fits(result))

def of_floats(op: Arithmetic, x: FL.F64, y: FL.F64) -> O.Outcome:
  match op:
    case plus{}:
      O.gives{A.cypher_float{FL.add(x, y)}}
    case minus{}:
      O.gives{A.cypher_float{FL.sub(x, y)}}
    case times{}:
      O.gives{A.cypher_float{FL.mul(x, y)}}
    case divide{}:
      O.gives{A.cypher_float{FL.div(x, y)}}
    case modulo{}:
      O.gives{A.cypher_float{FL.rem(x, y)}}
    case power{}:
      O.gives{A.cypher_float{FL.pow(x, y)}}

# two integers give an integer, but ^ a float
def of_integers(op: Arithmetic, +x: W.W64, +y: W.W64) -> O.Outcome:
  match op:
    case plus{}:
      fits(W.i64_add_checked(x, y))
    case minus{}:
      fits(W.i64_sub_checked(x, y))
    case times{}:
      fits(W.i64_mul_checked(x, y))
    case divide{}:
      by(y, I.quotient(W.i64_divmod_checked(x, y)))
    case modulo{}:
      by(y, I.remainder(W.i64_divmod_checked(x, y)))
    case power{}:
      O.gives{A.cypher_float{FL.pow(I.integer_to_float(A.cypher_integer{x}), I.integer_to_float(A.cypher_integer{y}))}}

# the calendar's answer
def calendar(r: T.TResult) -> O.Outcome:
  match r:
    case T.t_ok{v}:
      O.gives{v}
    case T.t_err{_}:
      O.fails{"ArgumentError"}
    case T.t_none{}:
      O.type_error()

def of_temporal(op: Arithmetic, a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  match op:
    case plus{}:
      calendar(T.temporal_add(a, b))
    case minus{}:
      calendar(T.temporal_sub(a, b))
    case times{}:
      calendar(T.temporal_mul(a, b))
    case divide{}:
      calendar(T.temporal_div(a, b))
    case _:
      O.type_error()

# an operator on two values, neither a string nor a list, nor null: numbers,
# and the calendar's for a duration and another value
def of_numbers(+op: Arithmetic, +a: A.CypherValue, +b: A.CypherValue) -> O.Outcome:
  match a b:
    case A.cypher_null{} _:
      O.gives{A.cypher_null{}}
    case _ A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case A.cypher_integer{x} A.cypher_integer{y}:
      of_integers(op, x, y)
    case A.cypher_float{x} A.cypher_float{y}:
      of_floats(op, x, y)
    case A.cypher_integer{x} A.cypher_float{y}:
      of_floats(op, I.integer_to_float(A.cypher_integer{x}), y)
    case A.cypher_float{x} A.cypher_integer{y}:
      of_floats(op, x, I.integer_to_float(A.cypher_integer{y}))
    case _ _:
      of_temporal(op, a, b)

# a number's text, as toString gives it
def number_text(n: A.CypherValue) -> String:
  match n:
    case A.cypher_integer{x}:
      W.i64_show(x)
    case A.cypher_float{x}:
      FL.show(x)
    case _:
      ""

# [[a + b]]
def v_add(+a: A.CypherValue, +b: A.CypherValue) -> O.Outcome:
  match a b:
    case A.cypher_null{} _:
      O.gives{A.cypher_null{}}
    case _ A.cypher_null{}:
      O.gives{A.cypher_null{}}
    # lists are concatenated; a list and a value: appended or prepended (List4)
    case A.cypher_list{xs} A.cypher_list{ys}:
      O.gives{A.cypher_list{List.append(&2, A.CypherValue, xs, ys)}}
    case A.cypher_list{xs} _:
      O.gives{A.cypher_list{List.append(&2, A.CypherValue, xs, [b])}}
    case _ A.cypher_list{ys}:
      O.gives{A.cypher_list{a <> ys}}
    # strings are concatenated; a string and a number: the number's text (Neo4j)
    case A.cypher_string{x} A.cypher_string{y}:
      O.gives{A.cypher_string{String.append(x, y)}}
    case A.cypher_string{x} A.cypher_integer{_}:
      O.gives{A.cypher_string{String.append(x, number_text(b))}}
    case A.cypher_string{x} A.cypher_float{_}:
      O.gives{A.cypher_string{String.append(x, number_text(b))}}
    case A.cypher_integer{_} A.cypher_string{y}:
      O.gives{A.cypher_string{String.append(number_text(a), y)}}
    case A.cypher_float{_} A.cypher_string{y}:
      O.gives{A.cypher_string{String.append(number_text(a), y)}}
    case A.cypher_bytes{_} A.cypher_bytes{_}:
      O.undefined{}
    case _ _:
      of_numbers(plus{}, a, b)

def v_sub(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  of_numbers(minus{}, a, b)

def v_mul(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  of_numbers(times{}, a, b)

def v_div(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  of_numbers(divide{}, a, b)

def v_mod(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  of_numbers(modulo{}, a, b)

def v_pow(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  of_numbers(power{}, a, b)

# +a is a
def v_plus(a: A.CypherValue) -> O.Outcome:
  match a:
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case A.cypher_integer{x}:
      O.gives{A.cypher_integer{x}}
    case A.cypher_float{x}:
      O.gives{A.cypher_float{x}}
    case _:
      O.type_error()

# -a is 0 - a (the least integer has no negation: an ArithmeticError)
def v_minus(a: A.CypherValue) -> O.Outcome:
  match a:
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case A.cypher_integer{x}:
      fits(W.i64_sub_checked(W.W64{0, 0}, x))
    case A.cypher_float{x}:
      O.gives{A.cypher_float{FL.sub(FL.zero(False{}), x)}}
    case _:
      O.type_error()
