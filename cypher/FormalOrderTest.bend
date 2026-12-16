# FormalOrder.bend's semantics of <, <=, >, >= against the evaluator, on
# every pair of the values below under each of the four operators: wherever
# the semantics defines a value, E.apply_binary must return it. Compile and
# run (bend FormalOrderTest.bend -o t && ./t): the answer is (comparisons, of
# which defined, of which the evaluator disagrees, the first disagreement's
# position + 1).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Word64.bend as W
import ./Float64.bend as FL
import ./FormalOrder.bend as S

type Tally is Data:
  tally{seen: U32, defined: U32, wrong: U32, first: U32}

def i(hi: U32, lo: U32) -> A.CypherValue:
  A.cypher_integer{W.W64{hi, lo}}

def s(text: String) -> A.CypherValue:
  A.cypher_string{text}

def values() -> List<&2, A.CypherValue>:
  [
    A.cypher_null{},
    i(0, 0), i(0, 1), i(0, 2), i(0, 2147483647), i(0, 2147483648), i(0, 4294967295),
    i(1, 0), i(1, 5), i(2, 0), i(2, 5), i(2147483647, 0), i(2147483647, 4294967295),
    i(2147483648, 0), i(2147483648, 1), i(2147483648, 4294967295), i(2147483649, 0),
    i(4294967294, 5), i(4294967295, 0), i(4294967295, 2147483648), i(4294967295, 4294967294), i(4294967295, 4294967295),
    s(""), s("a"), s("b"), s("B"), s("aa"), s("ab"), s("abc"), s("abd"), s("b a"), s("ba"), s("z"), s("é"), s("aé"), s("a€"), s("€"), s("0"), s("10"), s("9"),
    A.cypher_bool{True{}}, A.cypher_bool{False{}},
    A.cypher_float{FL.F64{1072693248, 0}}, A.cypher_float{FL.F64{2146959360, 0}},
    A.cypher_list{Nil{}}, A.cypher_list{[i(0, 1)]}, A.cypher_list{[A.cypher_null{}]},
    A.cypher_map{Nil{}}, A.cypher_map{[A.cypher_map_entry{"a", i(0, 1)}]},
    A.cypher_bytes{[1, 2]}, A.cypher_point{"p"}, A.cypher_path{Nil{}},
  ]

def agrees(spec: Maybe<&2, A.CypherValue>, got: R.CypherEval<A.CypherValue>) -> Bool:
  match spec:
    case None{}:
      True{}
    case Some{v}:
      match got:
        case R.eval_ok{w}:
          R.value_eq(v, w)
        case R.eval_error{error}:
          False{}

def defined(spec: Maybe<&2, A.CypherValue>) -> U32:
  match spec:
    case None{}:
      0
    case Some{v}:
      1

def step(+spec: Maybe<&2, A.CypherValue>, got: R.CypherEval<A.CypherValue>, t: Tally) -> Tally:
  match t:
    case tally{+seen, known, wrong, +first}:
      +bad = Bool.pick(U32, agrees(spec, got), 0, 1)
      tally{U32.add(seen, 1), U32.add(known, defined(spec)), U32.add(wrong, bad),
        Bool.pick(U32, Bool.and(U32.is_eq(first, 0), U32.is_eq(bad, 1)), U32.add(seen, 1), first)}

def pair(+a: A.CypherValue, +b: A.CypherValue, t: Tally) -> Tally:
  step(S.v_ge(a, b), E.apply_binary(A.binary_ge{}, a, b),
    step(S.v_gt(a, b), E.apply_binary(A.binary_gt{}, a, b),
      step(S.v_le(a, b), E.apply_binary(A.binary_le{}, a, b),
        step(S.v_lt(a, b), E.apply_binary(A.binary_lt{}, a, b), t))))

def row(+a: A.CypherValue, bs: List<&2, A.CypherValue>, t: Tally) -> Tally:
  match bs:
    case Nil{}:
      t
    case b <> rest:
      row(a, rest, pair(a, b, t))

def rows(xs: List<&2, A.CypherValue>, +ys: List<&2, A.CypherValue>, t: Tally) -> Tally:
  match xs:
    case Nil{}:
      t
    case a <> rest:
      rows(rest, ys, row(a, ys, t))

def main() -> Tally:
  rows(values(), values(), tally{0, 0, 0, 0})
