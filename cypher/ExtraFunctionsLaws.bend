import Base
import ./Float64.bend as FL
import ./FloatMath.bend as FM
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Integer.bend as I
import ./ExtraFunctions.bend as X
import ./ExprEval.bend as E

# Laws of ExtraFunctions.bend (and its dispatch through ExprEval), kept out of
# the module itself: every query file imports it, and plain bend re-checks the
# laws of everything a file imports, so float-math laws there cost each check
# about 10 s and 0.9 GB.

law string_functions:
  {[
    X.apply_extra("left", "left", [A.cypher_string{"hello"}, A.cypher_integer{3}]),
    X.apply_extra("right", "right", [A.cypher_string{"hello"}, A.cypher_integer{3}]),
    X.apply_extra("left", "left", [A.cypher_string{"hi"}, A.cypher_integer{5}]),
    X.apply_extra("left", "left", [A.cypher_null{}, A.cypher_null{}]),
    X.apply_extra("lTrim", "ltrim", [A.cypher_string{"   hello"}]),
    X.apply_extra("rTrim", "rtrim", [A.cypher_string{"hello   "}]),
    X.apply_extra("trim", "trim", [A.cypher_string{" \t hello \n "}]),
    X.apply_extra("replace", "replace", [A.cypher_string{"hello"}, A.cypher_string{"l"}, A.cypher_string{"w"}]),
    X.apply_extra("replace", "replace", [A.cypher_string{"abc"}, A.cypher_string{""}, A.cypher_string{"-"}]),
    X.apply_extra("replace", "replace", [A.cypher_string{"aaa"}, A.cypher_string{"aa"}, A.cypher_string{"b"}]),
    X.apply_extra("toUpper", "toupper", [A.cypher_string{"hello"}]),
    X.apply_extra("replace", "replace", [A.cypher_string{"x"}, A.cypher_null{}, A.cypher_string{"y"}]),
  ] == [
    R.eval_ok{A.cypher_string{"hel"}},
    R.eval_ok{A.cypher_string{"llo"}},
    R.eval_ok{A.cypher_string{"hi"}},
    R.eval_ok{A.cypher_null{}},
    R.eval_ok{A.cypher_string{"hello"}},
    R.eval_ok{A.cypher_string{"hello"}},
    R.eval_ok{A.cypher_string{"hello"}},
    R.eval_ok{A.cypher_string{"hewwo"}},
    R.eval_ok{A.cypher_string{"-a-b-c-"}},
    R.eval_ok{A.cypher_string{"ba"}},
    R.eval_ok{A.cypher_string{"HELLO"}},
    R.eval_ok{A.cypher_null{}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def string_functions():
  {==}

law string_function_errors:
  {[
    X.apply_extra("left", "left", [A.cypher_string{"hello"}, A.cypher_null{}]),
    X.apply_extra("right", "right", [A.cypher_string{"hello"}, A.cypher_negative_integer{1}]),
    X.apply_extra("trim", "trim", [A.cypher_integer{1}]),
    X.apply_extra("toUpper", "toupper", [A.cypher_string{"a"}, A.cypher_string{"b"}]),
  ] == [
    R.eval_error{R.runtime_argument_error{"left", "length must be a non-negative integer"}},
    R.eval_error{R.runtime_argument_error{"right", "length must be a non-negative integer"}},
    R.eval_error{R.runtime_type_error{"string", "integer"}},
    R.eval_error{R.runtime_function_arity{"toUpper", 1, 2}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def string_function_errors():
  {==}

law is_empty_function:
  {[
    X.apply_extra("isEmpty", "isempty", [A.cypher_null{}]),
    X.apply_extra("isEmpty", "isempty", [A.cypher_list{Nil{}}]),
    X.apply_extra("isEmpty", "isempty", [A.cypher_list{[A.cypher_null{}]}]),
    X.apply_extra("isEmpty", "isempty", [A.cypher_map{Nil{}}]),
    X.apply_extra("isEmpty", "isempty", [A.cypher_map{[A.cypher_map_entry{"k", A.cypher_null{}}]}]),
    X.apply_extra("isEmpty", "isempty", [A.cypher_string{""}]),
    X.apply_extra("isEmpty", "isempty", [A.cypher_string{"a"}]),
  ] == [
    R.eval_ok{A.cypher_null{}},
    R.eval_ok{A.cypher_bool{True{}}},
    R.eval_ok{A.cypher_bool{False{}}},
    R.eval_ok{A.cypher_bool{True{}}},
    R.eval_ok{A.cypher_bool{False{}}},
    R.eval_ok{A.cypher_bool{True{}}},
    R.eval_ok{A.cypher_bool{False{}}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def is_empty_function():
  {==}

# null in, null out; pi() and e(); a non-number is a type error
law math_functions:
  {[
    X.apply_extra("sin", "sin", [A.cypher_null{}]),
    X.apply_extra("atan2", "atan2", [A.cypher_integer{1}, A.cypher_null{}]),
    X.apply_extra("pi", "pi", Nil{}),
    X.apply_extra("e", "e", Nil{}),
    X.apply_extra("cos", "cos", [A.cypher_integer{0}]),
    X.apply_extra("exp", "exp", [A.cypher_integer{0}]),
    X.apply_extra("log", "log", [A.cypher_integer{1}]),
    X.apply_extra("sin", "sin", [A.cypher_string{"x"}]),
    X.apply_extra("pi", "pi", [A.cypher_integer{1}]),
  ] == [
    R.eval_ok{A.cypher_null{}},
    R.eval_ok{A.cypher_null{}},
    R.eval_ok{A.cypher_float{FL.F64{1074340347, 1413754136}}},
    R.eval_ok{A.cypher_float{FL.F64{1074118410, 2333366121}}},
    R.eval_ok{A.cypher_float{FL.F64{1072693248, 0}}},
    R.eval_ok{A.cypher_float{FL.F64{1072693248, 0}}},
    R.eval_ok{A.cypher_float{FL.F64{0, 0}}},
    R.eval_error{R.runtime_type_error{"number", "string"}},
    R.eval_error{R.runtime_function_arity{"pi", 0, 1}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def math_functions():
  {==}

# the reference's example: ages 13, 33 and 44 (stDev 15.716233645501712,
# stDevP 12.832251036613439); fewer than two values give 0.0
law stdev_aggregates:
  {[
    X.stdev_values([A.cypher_integer{13}, A.cypher_null{}, A.cypher_integer{33}, A.cypher_integer{44}], False{}),
    X.stdev_values([A.cypher_integer{13}, A.cypher_integer{33}, A.cypher_integer{44}], True{}),
    X.stdev_values([A.cypher_float{FL.F64{1074003968, 0}}], False{}),
    X.stdev_values(Nil{}, True{}),
    X.stdev_values([A.cypher_string{"a"}], False{}),
  ] == [
    R.eval_ok{A.cypher_float{FL.F64{1076850358, 757560077}}},
    R.eval_ok{A.cypher_float{FL.F64{1076472348, 3469779510}}},
    R.eval_ok{A.cypher_float{FL.F64{0, 0}}},
    R.eval_ok{A.cypher_float{FL.F64{0, 0}}},
    R.eval_error{R.runtime_type_error{"number", "string"}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def stdev_aggregates():
  {==}

law extra_functions_dispatch:
  {[
    E.check(E.call("toUpper", [A.expr_literal{A.cypher_string{"abc"}}])),
    E.check(E.call("ISEMPTY", [A.expr_list{Nil{}}])),
    E.check(E.call("pi", Nil{})),
    E.aggregate_values("stdev", False{}, [A.cypher_integer{2}, A.cypher_integer{4}]),
    E.aggregate_values("stdevp", True{}, [A.cypher_integer{2}, A.cypher_integer{2}, A.cypher_integer{4}]),
  ] == [
    R.eval_ok{A.cypher_string{"ABC"}},
    R.eval_ok{A.cypher_bool{True{}}},
    R.eval_ok{A.cypher_float{FL.F64{1074340347, 1413754136}}},
    R.eval_ok{A.cypher_float{FL.F64{1073127582, 1719614413}}},
    R.eval_ok{A.cypher_float{FL.F64{1072693248, 0}}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def extra_functions_dispatch():
  {==}
