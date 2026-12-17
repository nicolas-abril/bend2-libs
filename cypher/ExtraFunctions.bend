import Base
import ./Float64.bend as FL
import ./FloatMath.bend as FM
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Integer.bend as I
import ./Word64.bend as W

# The openCypher 9 functions beyond ExprEval's own dispatch: the
# trigonometric and logarithmic functions (pi, e, sin, cos, tan, cot, asin,
# acos, atan, atan2, degrees, radians, haversin, exp, log, log10), the string
# functions left, right, lTrim, rTrim, trim, replace and toUpper, Neo4j's
# isEmpty, and the stDev/stDevP aggregates (their arithmetic; ExprEval
# collects the values).
#
# Null in gives null out. A number outside a function's domain gives what
# Java's Math does (asin(2) and log(-1) are NaN, log(0) is -Infinity, cot(0)
# is Infinity), as sqrt already does here.

def arity_error(+name: String, +expected: U32, +args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  R.eval_error{R.runtime_function_arity{name, expected, R.runtime_list_length(A.CypherValue, args)}}

def ok_float(x: FL.F64) -> R.CypherEval<A.CypherValue>:
  R.eval_ok{A.cypher_float{x}}

def number_as_float(+value: A.CypherValue) -> Maybe<&2, FL.F64>:
  match value:
    case A.cypher_integer{_}:
      Some{I.integer_to_float(value)}
    case A.cypher_float{x}:
      Some{x}
    case _:
      None{}

def float_of(+value: A.CypherValue, +number: Maybe<&2, FL.F64>, f: FL.F64 -> FL.F64) -> R.CypherEval<A.CypherValue>:
  match number:
    case Some{x}:
      ok_float(f(x))
    case None{}:
      R.type_error("number", value)

# ---------------------------------------------------------------- numeric

# Outside its domain a function returns null, as the openCypher 9 reference
# specifies: log(0), log10(0), cot(0), asin/acos beyond [-1, 1], and (for the
# same reason) logarithms of negative numbers.
def float_of_dom(+value: A.CypherValue, +number: Maybe<&2, FL.F64>, ok: FL.F64 -> Bool, f: FL.F64 -> FL.F64) -> R.CypherEval<A.CypherValue>:
  match number:
    case Some{+x}:
      Bool.pick(R.CypherEval<A.CypherValue>, ok(x), ok_float(f(x)), R.eval_ok{A.cypher_null{}})
    case None{}:
      R.type_error("number", value)

def math1_dom(+name: String, +args: List<&2, A.CypherValue>, ok: FL.F64 -> Bool, f: FL.F64 -> FL.F64) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_null{}]:
      R.eval_ok{A.cypher_null{}}
    case [+value]:
      float_of_dom(value, number_as_float(value), ok, f)
    case _:
      arity_error(name, 1, args)

def positive(+x: FL.F64) -> Bool:
  FL.lt(FL.F64{0, 0}, x)

def unit_range(+x: FL.F64) -> Bool:
  Bool.and(FL.le(FL.F64{3220176896, 0}, x), FL.le(x, FL.F64{1072693248, 0}))

def non_zero(+x: FL.F64) -> Bool:
  Bool.and(Bool.not(FL.is_zero(x)), Bool.not(FL.is_nan(x)))

def math1(+name: String, +args: List<&2, A.CypherValue>, f: FL.F64 -> FL.F64) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_null{}]:
      R.eval_ok{A.cypher_null{}}
    case [+value]:
      float_of(value, number_as_float(value), f)
    case _:
      arity_error(name, 1, args)

def atan2.go(+y: A.CypherValue, +x: A.CypherValue, fy: Maybe<&2, FL.F64>, fx: Maybe<&2, FL.F64>) -> R.CypherEval<A.CypherValue>:
  match fy fx:
    case Some{a} Some{b}:
      ok_float(FM.atan2(a, b))
    case None{} _:
      R.type_error("number", y)
    case _ None{}:
      R.type_error("number", x)

def atan2_value(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_null{}, _]:
      R.eval_ok{A.cypher_null{}}
    case [_, A.cypher_null{}]:
      R.eval_ok{A.cypher_null{}}
    case [+y, +x]:
      atan2.go(y, x, number_as_float(y), number_as_float(x))
    case _:
      arity_error("atan2", 2, args)

def constant(+name: String, +args: List<&2, A.CypherValue>, x: FL.F64) -> R.CypherEval<A.CypherValue>:
  match args:
    case Nil{}:
      ok_float(x)
    case _:
      arity_error(name, 0, args)

# ---------------------------------------------------------------- strings

# Java's Character.isWhitespace (what Neo4j's trim functions remove)
def is_whitespace(+c: Char) -> Bool:
  match c:
    case Chr{+x}:
      Bool.or(
        Bool.or(Bool.and(U32.is_ge(x, 9), U32.is_le(x, 13)), Bool.and(U32.is_ge(x, 28), U32.is_le(x, 32))),
        Bool.and(U32.is_ge(x, 5760), Bool.or(
          U32.is_eq(x, 5760),
          Bool.or(
            Bool.and(U32.is_ge(x, 8192), Bool.and(U32.is_le(x, 8202), Bool.not(U32.is_eq(x, 8199)))),
            Bool.or(U32.is_eq(x, 8232), Bool.or(U32.is_eq(x, 8233), Bool.or(U32.is_eq(x, 8287), U32.is_eq(x, 12288))))
          )
        ))
      )

def ltrim(s: String) -> String:
  match s:
    case SNil{}:
      SNil{}
    case SCon{+h, +t}:
      Bool.pick(String, is_whitespace(h), ltrim(t), SCon{h, t})

def rtrim(+s: String) -> String:
  String.reverse(ltrim(String.reverse(s)))

def trim(+s: String) -> String:
  rtrim(ltrim(s))

# Java's String.replace: every occurrence, left to right; an empty search
# string matches before each character and at the end
def replace.empty(s: String, +rep: String) -> String:
  match s:
    case SNil{}:
      rep
    case SCon{h, t}:
      String.append(rep, SCon{h, replace.empty(t, rep)})

# a structural walk on s: skip counts the characters of an occurrence still to
# drop, out is the result so far reversed (rev_rep: the replacement reversed)
def replace.go(s: String, skip: Nat, +search: String, +rev_rep: String, +n: Nat, +out: String) -> String:
  match s:
    case SNil{}:
      String.reverse(out)
    case SCon{+h, +t}:
      match skip:
        case 1n+k:
          replace.go(t, k, search, rev_rep, n, out)
        case 0n:
          +hit = String.starts_with(SCon{h, t}, search)
          replace.go(
            t,
            Bool.pick(Nat, hit, Nat.sub(n, 1n), 0n),
            search,
            rev_rep,
            n,
            Bool.pick(String, hit, String.append(rev_rep, out), SCon{h, out})
          )

def replace(+s: String, +search: String, +rep: String) -> String:
  Bool.pick(String, String.is_empty(search), replace.empty(s, rep), replace.go(s, 0n, search, String.reverse(rep), String.length(search), ""))

def string1(+name: String, +args: List<&2, A.CypherValue>, f: String -> String) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_null{}]:
      R.eval_ok{A.cypher_null{}}
    case [A.cypher_string{s}]:
      R.eval_ok{A.cypher_string{f(s)}}
    case [value]:
      R.type_error("string", value)
    case _:
      arity_error(name, 1, args)

def replace_value(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_null{}, _, _]:
      R.eval_ok{A.cypher_null{}}
    case [_, A.cypher_null{}, _]:
      R.eval_ok{A.cypher_null{}}
    case [_, _, A.cypher_null{}]:
      R.eval_ok{A.cypher_null{}}
    case [A.cypher_string{s}, A.cypher_string{search}, A.cypher_string{rep}]:
      R.eval_ok{A.cypher_string{replace(s, search, rep)}}
    case [A.cypher_string{_}, A.cypher_string{_}, value]:
      R.type_error("string", value)
    case [A.cypher_string{_}, value, _]:
      R.type_error("string", value)
    case [value, _, _]:
      R.type_error("string", value)
    case _:
      arity_error("replace", 3, args)

def left_right(+left: Bool, +s: String, +n: U32) -> String:
  match left:
    case True{}:
      String.take(s, U32.to_nat(n))
    case False{}:
      String.reverse(String.take(String.reverse(s), U32.to_nat(n)))

def length_error(+name: String) -> R.CypherEval<A.CypherValue>:
  R.eval_error{R.runtime_argument_error{name, "length must be a non-negative integer"}}

# left(s, n) and right(s, n): n non-negative (null for s gives null, null for n an error)
# the first or last n characters (all of them when n is past 2^32)
def left_right_count(+name: String, +left: Bool, +s: String, n: W.W64) -> R.CypherEval<A.CypherValue>:
  match n:
    case W.W64{+hi, lo}:
      Bool.pick(
        R.CypherEval<A.CypherValue>,
        W.i32_neg(hi),
        length_error(name),
        R.eval_ok{A.cypher_string{Bool.pick(String, U32.is_zero(hi), left_right(left, s, lo), s)}}
      )

def left_right_value(+name: String, +left: Bool, +args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_null{}, _]:
      R.eval_ok{A.cypher_null{}}
    case [A.cypher_string{s}, A.cypher_integer{n}]:
      left_right_count(name, left, s, n)
    case [A.cypher_string{_}, A.cypher_null{}]:
      length_error(name)
    case [A.cypher_string{_}, value]:
      R.type_error("integer", value)
    case [value, _]:
      R.type_error("string", value)
    case _:
      arity_error(name, 2, args)

# ---------------------------------------------------------------- isEmpty

def is_empty_value(+args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match args:
    case [A.cypher_null{}]:
      R.eval_ok{A.cypher_null{}}
    case [A.cypher_list{Nil{}}]:
      R.eval_ok{A.cypher_bool{True{}}}
    case [A.cypher_list{_}]:
      R.eval_ok{A.cypher_bool{False{}}}
    case [A.cypher_map{Nil{}}]:
      R.eval_ok{A.cypher_bool{True{}}}
    case [A.cypher_map{_}]:
      R.eval_ok{A.cypher_bool{False{}}}
    case [A.cypher_string{s}]:
      R.eval_ok{A.cypher_bool{String.is_empty(s)}}
    case [value]:
      R.type_error("list, map, or string", value)
    case _:
      arity_error("isEmpty", 1, args)

# ---------------------------------------------------------------- dispatch

# the names apply_extra handles (ExprEval.function_kind_extra lists them too)
def is_extra(+name: String) -> Bool:
  match name:
    case "pi": True{}
    case "e": True{}
    case "sin": True{}
    case "cos": True{}
    case "tan": True{}
    case "cot": True{}
    case "asin": True{}
    case "acos": True{}
    case "atan": True{}
    case "atan2": True{}
    case "degrees": True{}
    case "radians": True{}
    case "haversin": True{}
    case "exp": True{}
    case "log": True{}
    case "log10": True{}
    case "left": True{}
    case "right": True{}
    case "ltrim": True{}
    case "rtrim": True{}
    case "trim": True{}
    case "replace": True{}
    case "toupper": True{}
    case "isempty": True{}
    case _: False{}

# name: lower case; original: as written (for messages)
def apply_extra(+original: String, +name: String, +args: List<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  match name:
    case "pi": constant(original, args, FM.pi())
    case "e": constant(original, args, FM.e())
    case "sin": math1(original, args, x => FM.sin(x))
    case "cos": math1(original, args, x => FM.cos(x))
    case "tan": math1(original, args, x => FM.tan(x))
    case "cot": math1_dom(original, args, x => non_zero(x), x => FM.cot(x))
    case "asin": math1_dom(original, args, x => unit_range(x), x => FM.asin(x))
    case "acos": math1_dom(original, args, x => unit_range(x), x => FM.acos(x))
    case "atan": math1(original, args, x => FM.atan(x))
    case "atan2": atan2_value(args)
    case "degrees": math1(original, args, x => FM.degrees(x))
    case "radians": math1(original, args, x => FM.radians(x))
    case "haversin": math1(original, args, x => FM.haversin(x))
    case "exp": math1(original, args, x => FL.exp(x))
    case "log": math1_dom(original, args, x => positive(x), x => FL.ln(x))
    case "log10": math1_dom(original, args, x => positive(x), x => FM.log10(x))
    case "left": left_right_value(original, True{}, args)
    case "right": left_right_value(original, False{}, args)
    case "ltrim": string1(original, args, s => ltrim(s))
    case "rtrim": string1(original, args, s => rtrim(s))
    case "trim": string1(original, args, s => trim(s))
    case "replace": replace_value(args)
    case "toupper": string1(original, args, s => String.to_upper(s))
    case "isempty": is_empty_value(args)
    case _: R.eval_error{R.runtime_unknown_function{original}}

# ---------------------------------------------------------------- stDev, stDevP

def is_number(+value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_integer{_}: True{}
    case A.cypher_float{_}: True{}
    case _: False{}

def or_zero(m: Maybe<&2, FL.F64>) -> FL.F64:
  match m:
    case Some{x}: x
    case None{}: FL.F64{0, 0}

def float_or_zero(+value: A.CypherValue) -> FL.F64:
  or_zero(number_as_float(value))

# the first value that is neither null nor a number
def stdev.bad(+values: List<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match values:
    case Nil{}:
      None{}
    case A.cypher_null{} <> rest:
      stdev.bad(rest)
    case +value <> rest:
      Bool.pick(Maybe<&2, A.CypherValue>, is_number(value), stdev.bad(rest), Some{value})

def stdev.result(+count: U32, +m2: FL.F64, +population: Bool) -> FL.F64:
  Bool.pick(FL.F64, U32.is_lt(count, 2), FL.F64{0, 0}, FL.sqrt(FL.div(m2, FL.from_u32(Bool.pick(U32, population, count, U32.sub(count, 1))))))

def stdev.step(+count: U32, +mean: FL.F64, +x: FL.F64) -> FL.F64:
  FL.add(mean, FL.div(FL.sub(x, mean), FL.from_u32(count)))

# Welford's running mean and sum of squared deviations (Neo4j's StdevFunction)
def stdev.go(+values: List<&2, A.CypherValue>, +count: U32, +mean: FL.F64, +m2: FL.F64, +population: Bool) -> FL.F64:
  match values:
    case Nil{}:
      stdev.result(count, m2, population)
    case A.cypher_null{} <> rest:
      stdev.go(rest, count, mean, m2, population)
    case value <> rest:
      +x = float_or_zero(value)
      +next = stdev.step(U32.add(count, 1), mean, x)
      stdev.go(rest, U32.add(count, 1), next, FL.add(m2, FL.mul(FL.sub(x, mean), FL.sub(x, next))), population)

def stdev.fin(bad: Maybe<&2, A.CypherValue>, +values: List<&2, A.CypherValue>, +population: Bool) -> R.CypherEval<A.CypherValue>:
  match bad:
    case Some{value}:
      R.type_error("number", value)
    case None{}:
      ok_float(stdev.go(values, 0, FL.F64{0, 0}, FL.F64{0, 0}, population))

def stdev_values(+values: List<&2, A.CypherValue>, +population: Bool) -> R.CypherEval<A.CypherValue>:
  stdev.fin(stdev.bad(values), values, population)
