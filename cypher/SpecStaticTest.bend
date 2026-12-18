# What a valid expression does when it runs (SpecStaticLaws.safe), tested on
# every expression of two levels over atoms of each type, and on every
# function of one argument or two: where the static check gives a type, the
# evaluator must give a value of it or an error of SpecStatic.may_fail. Compile
# and run (bend SpecStaticTest.bend -o t && ./t): the answer is (expressions,
# valid, with a value), then those on which it fails, with what came. Today it
# finds 224 (of 1424448 expressions, 510603 valid, 217370 with a value), all a
# pattern in the conditions of a pattern that is itself in another pattern's
# conditions, which PatternExprEval answers one level deep only.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Float64.bend as FL
import ./StaticTypes.bend as ST
import ./SpecStatic.bend as S
import ./Semantic.bend as SEM
import ./PatternExprEval.bend as PX
import ./ProjectionEval.bend as PRJ

type Tally is Data:
  tally{seen: U32, valid: U32, values: U32, wrong: List<&2, String>}


# a small graph and patterns over it (from the former FormalPatternTest)
def node(id: String) -> A.CypherNodeValue:
  A.cypher_node_value{id, Nil{}, Nil{}}

# (name)-->()
def out(name: String) -> A.CypherPattern:
  A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
    A.cypher_node_pattern{Some{name}, Nil{}, None{}, None{}},
    [A.cypher_relationship_segment{
      A.cypher_relationship_pattern{A.direction_right{}, None{}, Nil{}, A.range_none{}, None{}, None{}},
      A.cypher_node_pattern{None{}, Nil{}, None{}, None{}},
    }],
  }}]}

def database() -> R.CypherDatabase:
  R.cypher_database{[node("n0"), node("n1")], [A.cypher_relationship_value{"r0", "K", "n0", "n1", Nil{}}]}

def lit(v: A.CypherValue) -> A.CypherExpr:
  A.expr_literal{v}

def var(x: String) -> A.CypherExpr:
  A.expr_variable{x}

# p: a list whose elements disagree, so of unknown type; n: a property's value
def scope() -> List<&2, ST.SVar>:
  [
    ST.svar{"a", ST.st_node{}},
    ST.svar{"b", ST.st_node{}},
    ST.svar{"r", ST.st_rel{}},
    ST.svar{"l", ST.st_list{ST.st_int{}}},
    ST.svar{"p", ST.st_list{ST.st_any{}}},
    ST.svar{"m", ST.st_map{}},
    ST.svar{"n", ST.st_value{}},
    ST.svar{"s", ST.st_string{}},
    ST.svar{"w", ST.st_path{}},
  ]

def rel() -> A.CypherRelationshipValue:
  A.cypher_relationship_value{"r0", "K", "n0", "n1", Nil{}}

def row() -> List<&2, R.CypherBinding>:
  [
    R.cypher_binding{"a", A.cypher_node{node("n0")}},
    R.cypher_binding{"b", A.cypher_node{node("n1")}},
    R.cypher_binding{"r", A.cypher_relationship{rel()}},
    R.cypher_binding{"l", A.cypher_list{[A.int(1), A.int(2)]}},
    R.cypher_binding{"p", A.cypher_list{[A.int(1), A.cypher_string{"x"}, A.cypher_bool{True{}}, A.cypher_node{node("n0")}]}},
    R.cypher_binding{"m", A.cypher_map{[A.cypher_map_entry{"k", A.int(1)}]}},
    R.cypher_binding{"n", A.int(7)},
    R.cypher_binding{"s", A.cypher_string{"xyz"}},
    R.cypher_binding{"w", A.cypher_path{[A.cypher_node{node("n0")}, A.cypher_relationship{rel()}, A.cypher_node{node("n1")}]}},
  ]

def atoms() -> List<&2, A.CypherExpr>:
  [
    lit(A.cypher_null{}), lit(A.cypher_bool{True{}}), lit(A.int(0)), lit(A.int(1)), lit(A.cypher_float{FL.F64{1073741824, 0}}), lit(A.cypher_string{"k"}),
    A.expr_list{Nil{}}, var("a"), var("r"), var("l"), var("p"), var("m"), var("n"), var("s"), var("w"), var("unknown"), A.expr_property{var("q"), "k"}, A.expr_property{var("z"), "k"},
    A.expr_pattern{out("a")}, A.expr_exists{out("z")}, A.expr_index{var("p"), lit(A.int(2))}, A.expr_parameter{"q"}, A.expr_star{}, A.expr_count_star{},
  ]

def few() -> List<&2, A.CypherExpr>:
  [lit(A.cypher_null{}), lit(A.cypher_bool{True{}}), lit(A.int(0)), var("a"), var("l"), var("s"), var("p"), A.expr_pattern{out("a")}]

def ops() -> List<&2, A.CypherBinaryOp>:
  [
    A.binary_or{}, A.binary_xor{}, A.binary_and{}, A.binary_eq{}, A.binary_neq{}, A.binary_lt{}, A.binary_le{}, A.binary_gt{}, A.binary_ge{}, A.binary_in{},
    A.binary_starts_with{}, A.binary_ends_with{}, A.binary_contains{}, A.binary_add{}, A.binary_sub{}, A.binary_mul{}, A.binary_div{}, A.binary_mod{}, A.binary_pow{},
  ]

def with_ops(ops: List<&2, A.CypherBinaryOp>, +x: A.CypherExpr, +y: A.CypherExpr, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match ops:
    case Nil{}:
      rest
    case op <> more:
      A.expr_binary{op, x, y} <> with_ops(more, x, y, rest)

def calls(names: List<&2, String>, +args: List<&2, A.CypherExpr>, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match names:
    case Nil{}:
      rest
    case f <> more:
      A.expr_function{f, args, False{}} <> calls(more, args, rest)

# the functions with a type of their own
def typed_functions() -> List<&2, String>:
  ["labels", "type", "length", "properties", "nodes", "relationships", "head", "last", "size", "id", "toString", "toInteger", "toFloat", "toBoolean", "startNode", "endNode", "keys", "range", "split", "toLower", "toUpper", "isEmpty", "coalesce", "count", "shortestPath", "nope", "my.fn"]

def unaries(+x: A.CypherExpr) -> List<&2, A.CypherExpr>:
  +one = lit(A.int(1))
  [
    A.expr_unary{A.unary_not{}, x}, A.expr_unary{A.unary_minus{}, x}, A.expr_property{x, "k"}, A.expr_label_test{x, "L"},
    A.expr_slice{x, Some{one}, None{}, None{}}, A.expr_slice{var("l"), Some{x}, None{}, None{}},
    A.expr_binary{A.binary_is_null{}, x, lit(A.cypher_null{})},
    A.expr_list_comprehension{"i", x, None{}, var("i")},
    A.expr_list_comprehension{"i", x, Some{A.expr_binary{A.binary_gt{}, var("i"), one}}, A.expr_binary{A.binary_add{}, var("i"), one}},
    A.expr_quantifier{A.quantifier_all{}, "i", x, A.expr_binary{A.binary_and{}, var("i"), lit(A.cypher_bool{True{}})}},
    A.expr_reduce{"t", one, "i", x, A.expr_binary{A.binary_add{}, var("t"), var("i")}},
    A.expr_case{Some{x}, [A.cypher_case_branch{Some{x}, one, x}], None{}},
  ]

# the expressions with a pattern that holds x as a property and y as an inline
# WHERE, on a node or on a relationship
def patterns(+x: A.CypherExpr, +y: A.CypherExpr, +rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  +props : Maybe<&2, A.CypherExpr> = Some{A.expr_map{[A.cypher_map_entry_expr{"k", x}]}}
  +plain : A.CypherNodePattern = A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}}
  +free : A.CypherNodePattern = A.cypher_node_pattern{Some{"z"}, Nil{}, None{}, None{}}
  +node : A.CypherNodePattern = A.cypher_node_pattern{Some{"b"}, Nil{}, props, Some{y}}
  +link : A.CypherRelationshipPattern = A.cypher_relationship_pattern{A.direction_right{}, None{}, Nil{}, A.range_none{}, None{}, None{}}
  +full : A.CypherRelationshipPattern = A.cypher_relationship_pattern{A.direction_right{}, Some{"q"}, Nil{}, A.range_bounds{Some{1}, None{}}, props, Some{y}}
  +at_node : A.CypherPattern = A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{plain, [A.cypher_relationship_segment{link, node}]}}]}
  +at_link : A.CypherPattern = A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{plain, [A.cypher_relationship_segment{full, free}]}}]}
  A.expr_unary{A.unary_not{}, A.expr_pattern{at_node}} <> A.expr_exists{at_node} <> A.expr_exists{at_link}
    <> A.expr_pattern_comprehension{"", at_link, Some{y}, x} <> rest

def binaries(+x: A.CypherExpr, +y: A.CypherExpr, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  +one = lit(A.int(1))
  A.expr_index{x, y} <> A.expr_list{[x, y]} <> A.expr_map{[A.cypher_map_entry_expr{"k", x}, A.cypher_map_entry_expr{"j", y}]}
    <> A.expr_case{None{}, [A.cypher_case_branch{None{}, x, one}], Some{y}}
    <> A.expr_case{None{}, [A.cypher_case_branch{None{}, A.expr_binary{A.binary_eq{}, one, one}, x}], Some{y}}
    <> A.expr_list_comprehension{"i", var("l"), Some{x}, y}
    <> A.expr_quantifier{A.quantifier_single{}, "i", var("l"), x}
    <> A.expr_reduce{"t", x, "i", var("l"), y}
    <> A.expr_pattern_comprehension{"", out("a"), Some{x}, y}
    <> patterns(x, y, with_ops(ops(), x, y, rest))

def checked(+e: A.CypherExpr) -> R.CypherEval<ST.SType>:
  SEM.sx_value(scope(), ST.sagg_forbidden{}, e)

def error_name(e: R.CypherRuntimeError) -> String:
  match e:
    case R.runtime_unbound_variable{x}:
      "unbound " ++ x
    case R.runtime_unsupported_pattern{}:
      "unsupported pattern"
    case R.runtime_unsupported_expression{}:
      "unsupported expression"
    case R.runtime_unknown_function{x}:
      "unknown function " ++ x
    case _:
      "another error"

def some_if(b: Bool, x: String, rest: List<&2, String>) -> List<&2, String>:
  match b:
    case True{}:
      rest
    case False{}:
      x <> rest

def outcome(r: R.CypherEval<A.CypherValue>, +ty: ST.SType, +e: A.CypherExpr, +at: String, +seen: U32, +valid: U32, +values: U32, +wrong: List<&2, String>) -> Tally:
  match r:
    case R.eval_ok{v}:
      tally{seen, valid, U32.add(values, 1), some_if(S.fits(v, ty), at ++ PRJ.projection_expr_name(e) ++ ": not of its type", wrong)}
    case R.eval_error{+error}:
      tally{seen, valid, values, some_if(S.may_fail(error), at ++ PRJ.projection_expr_name(e) ++ ": " ++ error_name(error), wrong)}

def judge(valid: R.CypherEval<ST.SType>, +e: A.CypherExpr, +at: String, t: Tally) -> Tally:
  match valid t:
    case R.eval_error{_} tally{seen, valid, values, wrong}:
      tally{U32.add(seen, 1), valid, values, wrong}
    case R.eval_ok{ty} tally{seen, valid, values, wrong}:
      outcome(PX.eval_expression(e, database(), row(), Nil{}), ty, e, at, U32.add(seen, 1), U32.add(valid, 1), values, wrong)

def run(es: List<&2, A.CypherExpr>, +at: String, t: Tally) -> Tally:
  match es:
    case Nil{}:
      t
    case +e <> rest:
      run(rest, at, judge(checked(e), e, at, t))

def run_row(+x: A.CypherExpr, ys: List<&2, A.CypherExpr>, t: Tally) -> Tally:
  match ys:
    case Nil{}:
      t
    case +y <> rest:
      run_row(x, rest, run(binaries(x, y, calls(typed_functions(), [x, y], Nil{})), "[" ++ PRJ.projection_expr_name(x) ++ " | " ++ PRJ.projection_expr_name(y) ++ "] ", t))

def run_pairs(xs: List<&2, A.CypherExpr>, +ys: List<&2, A.CypherExpr>, t: Tally) -> Tally:
  match xs:
    case Nil{}:
      t
    case +x <> rest:
      run_pairs(rest, ys, run_row(x, ys, run(unaries(x), "", run(calls(ST.function_names(), [x], calls(typed_functions(), [x], Nil{})), "", t))))

def pair_row(+x: A.CypherExpr, ys: List<&2, A.CypherExpr>, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match ys:
    case Nil{}:
      rest
    case +y <> more:
      binaries(x, y, pair_row(x, more, rest))

def pairs(xs: List<&2, A.CypherExpr>, +ys: List<&2, A.CypherExpr>, rest: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match xs:
    case Nil{}:
      rest
    case +x <> more:
      pairs(more, ys, List.append(&2, A.CypherExpr, unaries(x), pair_row(x, ys, calls(typed_functions(), [x], rest))))

def lines(xs: List<&2, String>, n: Nat) -> String:
  match xs n:
    case x <> rest 1n+k:
      x ++ "\n" ++ lines(rest, k)
    case _ _:
      ""

def count_ending(xs: List<&2, String>, +end: String) -> U32:
  match xs:
    case Nil{}:
      0
    case x <> rest:
      U32.add(Bool.to_u32(String.ends_with(x, end)), count_ending(rest, end))

def show(t: Tally) -> String:
  match t:
    case tally{seen, valid, values, +wrong}:
      U32.show(seen) ++ " expressions, " ++ U32.show(valid) ++ " valid, " ++ U32.show(values) ++ " with a value, " ++ Nat.show(List.length(&2, String, wrong)) ++ " wrong, of which " ++ U32.show(count_ending(wrong, ": unsupported pattern")) ++ " a pattern in a property map, " ++ U32.show(count_ending(wrong, ": unbound z")) ++ " a property map that names a later node\n" ++ lines(wrong, 20n)

def main() -> IO(Unit):
  IO.print(show(run_pairs(pairs(few(), few(), Nil{}), few(), run_pairs(atoms(), atoms(), tally{0, 0, 0, Nil{}}))))
