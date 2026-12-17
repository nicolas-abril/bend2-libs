# Patterns in expressions, on every expression of two levels over a few atoms
# (three of them patterns): where the semantics (Formal.value, Formal.truth)
# defines an answer the evaluator must give it, and the static check
# (Semantic.sx) must refuse exactly the expressions in which a pattern stands
# where a value is read. Compile and run (bend FormalPatternTest.bend -o t &&
# ./t): the answer is (expressions, of which with a value, with a truth, on
# which the evaluator disagrees, accepted with a misplaced pattern, refused as
# UnexpectedSyntax with none): the last three must be 0.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Formal.bend as F
import ./PatternExprEval.bend as PX
import ./StaticTypes.bend as ST
import ./Semantic.bend as SEM

type Tally is Data:
  tally{seen: U32, values: U32, truths: U32, wrong: U32, accepted: U32, refused: U32}

def node(id: String) -> A.CypherNodeValue:
  A.cypher_node_value{id, Nil{}, Nil{}}

def database() -> R.CypherDatabase:
  R.cypher_database{[node("n0"), node("n1")], [A.cypher_relationship_value{"r0", "K", "n0", "n1", Nil{}}]}

def record() -> List<&2, R.CypherBinding>:
  [R.cypher_binding{"a", A.cypher_node{node("n0")}}, R.cypher_binding{"b", A.cypher_node{node("n1")}}]

# (name)-->()
def out(name: String) -> A.CypherPattern:
  A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
    A.cypher_node_pattern{Some{name}, Nil{}, None{}, None{}},
    [A.cypher_relationship_segment{
      A.cypher_relationship_pattern{A.direction_right{}, None{}, Nil{}, A.range_none{}, None{}, None{}},
      A.cypher_node_pattern{None{}, Nil{}, None{}, None{}},
    }],
  }}]}

# where a pattern may stand (test: e itself is tested), patterns' own
# expressions aside
def placed(m: Maybe<&2, A.CypherExpr>, +test: Bool) -> Bool:
  match m:
    case None{}:
      True{}
    case Some{e}:
      match e:
        case A.expr_pattern{_}:
          test
        case A.expr_property{base, _}:
          placed(Some{base}, False{})
        case A.expr_unary{A.unary_not{}, arg}:
          placed(Some{arg}, True{})
        case A.expr_unary{_, arg}:
          placed(Some{arg}, False{})
        case A.expr_binary{+op, left, right}:
          Bool.and(placed(Some{left}, F.is_logic(op)), placed(Some{right}, F.is_logic(op)))
        # shortestPath's one argument is a pattern
        case A.expr_function{"shortestPath", [A.expr_pattern{_}], False{}}:
          True{}
        case A.expr_function{"shortestPath", _, _}:
          False{}
        case A.expr_function{+name, arg <> rest, distinct}:
          Bool.and(placed(Some{arg}, False{}), placed(Some{A.expr_function{name, rest, distinct}}, False{}))
        case A.expr_case{input, Nil{}, fallback}:
          Bool.and(placed(input, False{}), placed(fallback, False{}))
        case A.expr_case{+input, A.cypher_case_branch{copy, when, then} <> rest, fallback}:
          Bool.and(placed(Some{when}, Maybe.is_none(&2, A.CypherExpr, input)), Bool.and(placed(Some{then}, False{}), Bool.and(placed(copy, False{}), placed(Some{A.expr_case{input, rest, fallback}}, False{}))))
        case A.expr_list{item <> rest}:
          Bool.and(placed(Some{item}, False{}), placed(Some{A.expr_list{rest}}, False{}))
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          Bool.and(placed(Some{value}, False{}), placed(Some{A.expr_map{rest}}, False{}))
        case A.expr_list_comprehension{_, list, where_expr, projection}:
          Bool.and(placed(Some{list}, False{}), Bool.and(placed(where_expr, True{}), placed(Some{projection}, False{})))
        case A.expr_quantifier{_, _, list, where_expr}:
          Bool.and(placed(Some{list}, False{}), placed(Some{where_expr}, True{}))
        case A.expr_pattern_comprehension{_, _, where_expr, projection}:
          Bool.and(placed(where_expr, True{}), placed(Some{projection}, False{}))
        case _:
          True{}

def atoms() -> List<&2, A.CypherExpr>:
  [
    A.expr_pattern{out("a")},
    A.expr_pattern{out("b")},
    A.expr_pattern{out("z")},
    A.expr_exists{out("a")},
    A.expr_literal{A.cypher_null{}},
    A.expr_literal{A.cypher_bool{True{}}},
    A.expr_literal{A.cypher_bool{False{}}},
    A.expr_literal{A.int(1)},
    A.expr_variable{"a"},
  ]

def few() -> List<&2, A.CypherExpr>:
  [
    A.expr_pattern{out("a")},
    A.expr_pattern{out("b")},
    A.expr_literal{A.cypher_null{}},
    A.expr_literal{A.cypher_bool{True{}}},
  ]

# the expressions with x under one operator
def unaries(+x: A.CypherExpr) -> List<&2, A.CypherExpr>:
  [
    A.expr_unary{A.unary_not{}, x},
    A.expr_unary{A.unary_minus{}, x},
    A.expr_binary{A.binary_is_null{}, x, A.expr_literal{A.cypher_null{}}},
    A.expr_property{x, "k"},
    A.expr_list{[x]},
    A.expr_function{"size", [x], False{}},
    A.expr_function{"shortestPath", [x], False{}},
    A.expr_case{None{}, [A.cypher_case_branch{None{}, x, A.expr_literal{A.int(1)}}], None{}},
  ]

def binaries(+x: A.CypherExpr, +y: A.CypherExpr) -> List<&2, A.CypherExpr>:
  [
    A.expr_binary{A.binary_or{}, x, y},
    A.expr_binary{A.binary_and{}, x, y},
    A.expr_binary{A.binary_xor{}, x, y},
    A.expr_binary{A.binary_eq{}, x, y},
    A.expr_list{[x, y]},
    A.expr_map{[A.cypher_map_entry_expr{"k", x}, A.cypher_map_entry_expr{"j", y}]},
    A.expr_function{"coalesce", [x, y], False{}},
    A.expr_case{None{}, [A.cypher_case_branch{None{}, x, y}], Some{A.expr_literal{A.int(0)}}},
    A.expr_case{None{}, [A.cypher_case_branch{None{}, x, A.expr_literal{A.int(1)}}, A.cypher_case_branch{None{}, y, A.expr_literal{A.int(2)}}], Some{x}},
    A.expr_case{Some{y}, [A.cypher_case_branch{Some{y}, x, A.expr_literal{A.int(1)}}], None{}},
    A.expr_list_comprehension{"i", A.expr_list{[A.expr_literal{A.int(1)}]}, Some{x}, y},
    A.expr_quantifier{A.quantifier_any{}, "i", A.expr_list{[A.expr_literal{A.int(1)}]}, A.expr_binary{A.binary_and{}, x, y}},
    A.expr_pattern_comprehension{"", out("a"), Some{x}, y},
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

def count(b: Bool) -> U32:
  match b:
    case True{}:
      1
    case False{}:
      0

# the static check's verdict: accepted, refused for a misplaced pattern, or
# refused for another reason
type Verdict is Data:
  verdict_ok{}
  verdict_misplaced{}
  verdict_other{}

def verdict(r: R.CypherEval<ST.SType>) -> Verdict:
  match r:
    case R.eval_ok{t}:
      verdict_ok{}
    case R.eval_error{R.runtime_semantic_error{category, detail}}:
      Bool.pick(Verdict, String.eq(detail, "UnexpectedSyntax"), verdict_misplaced{}, verdict_other{})
    case _:
      verdict_other{}

def checked(+e: A.CypherExpr, +test: Bool) -> Verdict:
  verdict(SEM.sx(Some{e}, [ST.svar{"a", ST.st_node{}}, ST.svar{"b", ST.st_node{}}, ST.svar{"z", ST.st_node{}}], SEM.read_of(test), ST.sagg_forbidden{}))

def is_accepted(v: Verdict) -> Bool:
  match v:
    case verdict_ok{}:
      True{}
    case _:
      False{}

def is_misplaced(v: Verdict) -> Bool:
  match v:
    case verdict_misplaced{}:
      True{}
    case _:
      False{}

def some(m: Maybe<&2, A.CypherValue>) -> Bool:
  Maybe.is_some(&2, A.CypherValue, m)

# misplaced, yet accepted; and the reverse
def slipped(+e: A.CypherExpr, +test: Bool) -> U32:
  count(Bool.and(Bool.not(placed(Some{e}, test)), is_accepted(checked(e, test))))

def overdone(+e: A.CypherExpr, +test: Bool) -> U32:
  count(Bool.and(placed(Some{e}, test), is_misplaced(checked(e, test))))

def add(t: Tally, +e: A.CypherExpr) -> Tally:
  match t:
    case tally{seen, values, truths, wrong, accepted, refused}:
      +got = PX.eval_expression(e, database(), record(), Nil{})
      +value = F.value(e, database(), record(), Nil{})
      +truth = F.truth(e, database(), record(), Nil{})
      tally{
        U32.add(seen, 1),
        U32.add(values, count(some(value))),
        U32.add(truths, count(some(truth))),
        U32.add(wrong, count(Bool.not(Bool.and(agrees(value, got), agrees(truth, got))))),
        U32.add(accepted, U32.add(slipped(e, True{}), slipped(e, False{}))),
        U32.add(refused, U32.add(overdone(e, True{}), overdone(e, False{}))),
      }

def run(es: List<&2, A.CypherExpr>, t: Tally) -> Tally:
  match es:
    case Nil{}:
      t
    case e <> rest:
      run(rest, add(t, e))

def all_unaries(xs: List<&2, A.CypherExpr>, +acc: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match xs:
    case Nil{}:
      acc
    case x <> rest:
      all_unaries(rest, List.append(&2, A.CypherExpr, unaries(x), acc))

def pair_row(+x: A.CypherExpr, ys: List<&2, A.CypherExpr>, +acc: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match ys:
    case Nil{}:
      acc
    case y <> rest:
      pair_row(x, rest, List.append(&2, A.CypherExpr, binaries(x, y), acc))

def all_binaries(xs: List<&2, A.CypherExpr>, +ys: List<&2, A.CypherExpr>, +acc: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match xs:
    case Nil{}:
      acc
    case x <> rest:
      all_binaries(rest, ys, pair_row(x, ys, acc))

def level1() -> List<&2, A.CypherExpr>:
  all_binaries(atoms(), atoms(), all_unaries(atoms(), atoms()))

def level2() -> List<&2, A.CypherExpr>:
  all_binaries(few(), level1(), all_binaries(level1(), few(), all_unaries(level1(), level1())))

def main() -> Tally:
  run(level2(), tally{0, 0, 0, 0, 0, 0})
