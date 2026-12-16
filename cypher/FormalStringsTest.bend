# FormalStrings.bend's semantics against the evaluator's operators, on every
# pair of 44 values (every string over a, b up to four characters, a few
# others, null, and values that are not strings) under STARTS WITH, ENDS WITH
# and CONTAINS. Compile and run (bend FormalStringsTest.bend -o t && ./t):
# the answer is (cases, of which defined, of which defined true, of which
# the evaluator disagrees, the first disagreement's position + 1).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./FormalStrings.bend as S

type Tally is Data:
  tally{seen: U32, defined: U32, trues: U32, wrong: U32, first: U32}

def values() -> List<&2, A.CypherValue>:
  [
    A.cypher_string{""},
    A.cypher_string{"a"},
    A.cypher_string{"b"},
    A.cypher_string{"aa"},
    A.cypher_string{"ab"},
    A.cypher_string{"ba"},
    A.cypher_string{"bb"},
    A.cypher_string{"aaa"},
    A.cypher_string{"aab"},
    A.cypher_string{"aba"},
    A.cypher_string{"abb"},
    A.cypher_string{"baa"},
    A.cypher_string{"bab"},
    A.cypher_string{"bba"},
    A.cypher_string{"bbb"},
    A.cypher_string{"aaaa"},
    A.cypher_string{"aaab"},
    A.cypher_string{"aaba"},
    A.cypher_string{"aabb"},
    A.cypher_string{"abaa"},
    A.cypher_string{"abab"},
    A.cypher_string{"abba"},
    A.cypher_string{"abbb"},
    A.cypher_string{"baaa"},
    A.cypher_string{"baab"},
    A.cypher_string{"baba"},
    A.cypher_string{"babb"},
    A.cypher_string{"bbaa"},
    A.cypher_string{"bbab"},
    A.cypher_string{"bbba"},
    A.cypher_string{"bbbb"},
    A.cypher_string{"abc"},
    A.cypher_string{"bca"},
    A.cypher_string{"abcabc"},
    A.cypher_string{"cabab"},
    A.cypher_string{"ababab"},
    A.cypher_string{"A"},
    A.cypher_string{"aB"},
    A.cypher_null{},
    A.cypher_bool{True{}},
    A.int(1),
    A.cypher_list{Nil{}},
    A.cypher_list{[A.cypher_string{"a"}]},
    A.cypher_map{Nil{}},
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

def is_true(spec: Maybe<&2, A.CypherValue>) -> U32:
  match spec:
    case Some{A.cypher_bool{True{}}}:
      1
    case _:
      0

def count(+spec: Maybe<&2, A.CypherValue>, got: R.CypherEval<A.CypherValue>, t: Tally) -> Tally:
  match t:
    case tally{+seen, known, trues, wrong, +first}:
      +bad = Bool.pick(U32, agrees(spec, got), 0, 1)
      tally{U32.add(seen, 1), U32.add(known, defined(spec)), U32.add(trues, is_true(spec)), U32.add(wrong, bad),
        Bool.pick(U32, Bool.and(U32.is_eq(first, 0), U32.is_eq(bad, 1)), U32.add(seen, 1), first)}

# the three operators on one pair
def pair(+a: A.CypherValue, +b: A.CypherValue, t: Tally) -> Tally:
  count(S.v_contains(a, b), E.apply_binary(A.binary_contains{}, a, b),
    count(S.v_ends_with(a, b), E.apply_binary(A.binary_ends_with{}, a, b),
      count(S.v_starts_with(a, b), E.apply_binary(A.binary_starts_with{}, a, b), t)))

def row(+a: A.CypherValue, bs: List<&2, A.CypherValue>, t: Tally) -> Tally:
  match bs:
    case Nil{}:
      t
    case +b <> rest:
      row(a, rest, pair(a, b, t))

def run(as: List<&2, A.CypherValue>, +bs: List<&2, A.CypherValue>, t: Tally) -> Tally:
  match as:
    case Nil{}:
      t
    case +a <> rest:
      run(rest, bs, row(a, bs, t))

def main() -> Tally:
  run(values(), values(), tally{0, 0, 0, 0, 0})
