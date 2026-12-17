# The evaluator against Formal.bend on some 60,000 expressions, as a compiled
# program (bend FormalTest.bend -o test && ./test): it prints how many were
# compared, how many the semantics leaves undefined, and the first ones where the
# two disagree. The law itself is FormalLaws.bend's.
import Base
import ./Word64.bend as W
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Runtime.bend as R
import ./PatternExprEval.bend as PX
import ./Outcome.bend as O
import ./Formal.bend as F
import ./Show.bend as S

def node(id: String, labels: List<&2, String>) -> A.CypherValue:
  A.cypher_node{A.cypher_node_value{id, labels, [A.cypher_map_entry{"k", A.int(7)}]}}

def rel(id: String) -> A.CypherValue:
  A.cypher_relationship{A.cypher_relationship_value{id, "T", "n1", "n2", [A.cypher_map_entry{"k", A.int(7)}]}}

def date(y: U32) -> A.CypherDate:
  A.cypher_ymd{y, 2, 3}

def clock(h: U32) -> A.CypherClock:
  A.cypher_hms{h, 30, 0, 5}

def dur(n: U32) -> A.CypherValue:
  A.cypher_duration{A.cypher_dur{W.W64{0, n}, W.W64{0, 2}, W.W64{0, 3}, 4}}

def samples() -> List<&2, A.CypherValue>:
  [
    A.cypher_null{}, A.cypher_bool{True{}}, A.cypher_bool{False{}},
    A.int(0), A.int(1), A.int(2), A.neg_int(1), A.neg_int(3), A.i64(2097152, 1), A.i64(2147483648, 0), A.i64(2147483647, 4294967295),
    A.cypher_float{FL.from_u32(0)}, A.cypher_float{FL.from_u32(1)}, A.cypher_float{FL.F64{1073217536, 0}}, A.cypher_float{FL.F64{1128267776, 0}},
    A.cypher_float{FL.nan()}, A.cypher_float{FL.inf(False{})}, A.cypher_float{FL.inf(True{})},
    A.cypher_string{""}, A.cypher_string{"a"}, A.cypher_string{"ab"}, A.cypher_string{"k"}, A.cypher_string{"year"},
    A.cypher_bytes{[1]}, A.cypher_bytes{[2]}, A.cypher_point{"p"}, A.cypher_point{"q"},
    A.cypher_date{date(2000)}, A.cypher_date{date(2001)},
    A.cypher_time{clock(10), 0}, A.cypher_time{clock(11), 3600}, A.cypher_time{clock(11), 0},
    A.cypher_local_time{clock(10)}, A.cypher_local_time{clock(11)},
    A.cypher_local_datetime{date(2000), clock(10)}, A.cypher_datetime{date(2000), clock(10), 0, ""}, A.cypher_datetime{date(2000), clock(11), 3600, ""},
    dur(1), dur(2),
    A.cypher_list{Nil{}}, A.cypher_list{[A.int(1)]}, A.cypher_list{[A.int(1), A.cypher_null{}]}, A.cypher_list{[A.int(1), A.int(2)]}, A.cypher_list{[A.cypher_null{}, A.int(2)]},
    A.cypher_list{[A.cypher_bool{True{}}, A.cypher_null{}]}, A.cypher_list{[A.cypher_bool{True{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}]}, A.cypher_list{[A.cypher_bytes{[1]}, A.int(1)]},
    A.cypher_list{[A.cypher_list{[A.int(1)]}, A.cypher_string{"a"}]},
    A.cypher_map{Nil{}}, A.cypher_map{[A.cypher_map_entry{"k", A.int(1)}]}, A.cypher_map{[A.cypher_map_entry{"k", A.cypher_null{}}]},
    A.cypher_map{[A.cypher_map_entry{"k", A.int(1)}, A.cypher_map_entry{"j", A.int(2)}]}, A.cypher_map{[A.cypher_map_entry{"j", A.cypher_null{}}, A.cypher_map_entry{"k", A.int(1)}]},
    node("n1", ["L"]), node("n2", Nil{}), node("deleted:n3", ["L"]), rel("r1"), rel("deleted:r2"),
    A.cypher_path{[node("n1", ["L"]), rel("r1"), node("n2", Nil{})]}, A.cypher_path{[node("n1", ["L"])]},
  ]

def graph() -> R.CypherDatabase:
  R.cypher_database{
    [A.cypher_node_value{"n1", ["L"], Nil{}}, A.cypher_node_value{"n2", Nil{}, Nil{}}],
    [A.cypher_relationship_value{"r1", "T", "n1", "n2", Nil{}}],
  }

# (a)-->(b)
def pattern() -> A.CypherPattern:
  A.cypher_pattern{[A.pattern_part_anonymous{A.cypher_pattern_chain{
    A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
    [A.cypher_relationship_segment{A.cypher_relationship_pattern{A.direction_right{}, None{}, Nil{}, A.range_none{}, None{}, None{}}, A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}}}],
  }}]}

def lit(v: A.CypherValue) -> A.CypherExpr:
  A.expr_literal{v}

def bin(op: A.CypherBinaryOp, x: A.CypherExpr, y: A.CypherExpr) -> A.CypherExpr:
  A.expr_binary{op, x, y}

def v(x: String) -> A.CypherExpr:
  A.expr_variable{x}

def wrong() -> A.CypherExpr:
  bin(A.binary_div{}, lit(A.int(1)), lit(A.int(0)))

# expressions of two values
def of_two(+a: A.CypherExpr, +b: A.CypherExpr) -> List<&2, A.CypherExpr>:
  [
    bin(A.binary_or{}, a, b), bin(A.binary_xor{}, a, b), bin(A.binary_and{}, a, b), bin(A.binary_eq{}, a, b), bin(A.binary_neq{}, a, b),
    bin(A.binary_lt{}, a, b), bin(A.binary_le{}, a, b), bin(A.binary_gt{}, a, b), bin(A.binary_ge{}, a, b), bin(A.binary_in{}, a, b),
    bin(A.binary_starts_with{}, a, b), bin(A.binary_ends_with{}, a, b), bin(A.binary_contains{}, a, b),
    bin(A.binary_add{}, a, b), bin(A.binary_sub{}, a, b), bin(A.binary_mul{}, a, b), bin(A.binary_div{}, a, b), bin(A.binary_mod{}, a, b), bin(A.binary_pow{}, a, b),
    A.expr_index{a, b},
    A.expr_slice{a, Some{b}, None{}, None{}},
    A.expr_slice{a, None{}, Some{b}, None{}},
    A.expr_case{Some{a}, [A.cypher_case_branch{None{}, b, lit(A.int(1))}, A.cypher_case_branch{None{}, a, lit(A.int(2))}, A.cypher_case_branch{None{}, wrong(), wrong()}], None{}},
    A.expr_case{None{}, [A.cypher_case_branch{None{}, a, lit(A.int(1))}, A.cypher_case_branch{None{}, b, wrong()}], Some{a}},
    A.expr_list_comprehension{"x", a, Some{bin(A.binary_eq{}, v("x"), b)}, A.expr_list{[v("x"), b]}},
    A.expr_list_comprehension{"x", a, Some{b}, v("x")},
    A.expr_reduce{"s", a, "x", b, bin(A.binary_add{}, v("s"), v("x"))},
    A.expr_map{[A.cypher_map_entry_expr{"p", a}, A.cypher_map_entry_expr{"q", a}, A.cypher_map_entry_expr{"p", b}]},
    A.expr_quantifier{A.quantifier_single{}, "x", a, bin(A.binary_lt{}, v("x"), b)},
    A.expr_function{"coalesce", [a, b], False{}},
  ]

def quantifiers(+a: A.CypherExpr, +p: A.CypherExpr) -> List<&2, A.CypherExpr>:
  [
    A.expr_quantifier{A.quantifier_all{}, "x", a, p}, A.expr_quantifier{A.quantifier_any{}, "x", a, p},
    A.expr_quantifier{A.quantifier_none{}, "x", a, p}, A.expr_quantifier{A.quantifier_single{}, "x", a, p},
  ]

# and of one
def of_one(+a: A.CypherExpr) -> List<&2, A.CypherExpr>:
  List.append(&2, A.CypherExpr, quantifiers(a, v("x")), List.append(&2, A.CypherExpr, quantifiers(a, bin(A.binary_gt{}, v("x"), lit(A.int(1)))), [
    A.expr_unary{A.unary_not{}, a}, A.expr_unary{A.unary_plus{}, a}, A.expr_unary{A.unary_minus{}, a},
    bin(A.binary_is_null{}, a, lit(A.cypher_null{})), bin(A.binary_is_not_null{}, a, lit(A.cypher_null{})),
    A.expr_property{a, "k"}, A.expr_property{a, "year"}, A.expr_label_test{a, "L"}, A.expr_label_test{a, "T"},
    bin(A.binary_and{}, a, wrong()), bin(A.binary_or{}, a, wrong()), bin(A.binary_or{}, wrong(), a),
    A.expr_slice{a, Some{lit(A.neg_int(2))}, Some{lit(A.int(5))}, None{}}, A.expr_slice{a, Some{wrong()}, Some{a}, None{}},
    A.expr_pattern_comprehension{"", pattern(), Some{a}, A.expr_list{[v("a"), a]}},
    bin(A.binary_and{}, A.expr_pattern{pattern()}, a),
    A.expr_function{"shortestPath", [A.expr_pattern{pattern()}], False{}}, A.expr_function{"allShortestPaths", [A.expr_pattern{pattern()}], False{}},
    A.expr_function{"size", [a], False{}}, A.expr_function{"head", [a], False{}}, A.expr_function{"last", [a], False{}}, A.expr_function{"tail", [a], False{}},
    A.expr_function{"keys", [a], False{}}, A.expr_function{"labels", [a], False{}}, A.expr_function{"type", [a], False{}}, A.expr_function{"id", [a], False{}},
    A.expr_function{"nodes", [a], False{}}, A.expr_function{"relationships", [a], False{}}, A.expr_function{"length", [a], False{}},
    A.expr_function{"properties", [a], False{}}, A.expr_function{"startNode", [a], False{}}, A.expr_function{"endNode", [a], False{}},
    A.expr_function{"abs", [a], False{}}, A.expr_function{"sign", [a], False{}}, A.expr_function{"toString", [a], False{}}, A.expr_function{"toInteger", [a], False{}},
    A.expr_function{"toFloat", [a], False{}}, A.expr_function{"toBoolean", [a], False{}}, A.expr_function{"reverse", [a], False{}}, A.expr_function{"toLower", [a], False{}},
    A.expr_function{"toUpper", [a], False{}}, A.expr_function{"trim", [a], False{}}, A.expr_function{"exists", [a], False{}}, A.expr_function{"size", [a], True{}}, A.expr_function{"size", [a, a], False{}},
    A.expr_function{"coalesce", [a], False{}}, A.expr_function{"coalesce", Nil{}, False{}}, A.expr_function{"isEmpty", [a], False{}},
    A.expr_parameter{"p"}, A.expr_parameter{"none"}, v("none"), A.expr_exists_subquery{Nil{}}, A.expr_function{"rand", Nil{}, False{}}, A.expr_count_star{},
  ]))

type Tally is Data:
  tally{compared: U32, undefined: U32, wrong: U32}

def same(+m: O.Outcome, +g: O.Outcome) -> Bool:
  match m g:
    case O.undefined{} _:
      True{}
    case O.gives{a} O.gives{b}:
      String.eq(S.show_value(a), S.show_value(b))
    case O.fails{a} O.fails{b}:
      String.eq(a, b)
    case _ _:
      False{}

def show(o: O.Outcome) -> String:
  match o:
    case O.undefined{}:
      "undefined"
    case O.gives{a}:
      S.show_value(a)
    case O.fails{a}:
      a

def is_undefined(o: O.Outcome) -> U32:
  match o:
    case O.undefined{}:
      1
    case _:
      0

# the first 20 disagreements are printed
def report(+n: U32, +ok: Bool, at: String, m: O.Outcome, g: O.Outcome) -> IO(Unit):
  match ok:
    case True{}:
      IO.pure(Unit, Unit{})
    case False{}:
      IO.print(Bool.pick(String, U32.is_lt(n, 20), at ++ ": " ++ show(m) ++ " but " ++ show(g), ""))

def each(es: List<&2, A.CypherExpr>, +t: Tally, +at: String, +i: U32) -> IO(Tally):
  match es:
    case Nil{}:
      IO.pure(Tally, t)
    case +e <> rest:
      tally{+c, +u, +w} = t
      +m : O.Outcome = F.meaning(~F.rows_found, e, graph(), Nil{}, [R.cypher_binding{"p", A.int(5)}])
      +g : O.Outcome = O.told(PX.eval_expression(e, graph(), Nil{}, [R.cypher_binding{"p", A.int(5)}]))
      +ok : Bool = same(m, g)
      IO.bind(Unit, Tally, report(w, ok, at ++ " form " ++ U32.show(i), m, g), _ => each(rest, tally{U32.add(c, 1), U32.add(u, is_undefined(m)), Bool.pick(U32, ok, w, U32.add(w, 1))}, at, U32.add(i, 1)))

def pairs(+a: A.CypherValue, bs: List<&2, A.CypherValue>, t: Tally) -> IO(Tally):
  match bs:
    case Nil{}:
      IO.pure(Tally, t)
    case +b <> rest:
      IO.bind(Tally, Tally, each(of_two(lit(a), lit(b)), t, S.show_value(a) ++ " , " ++ S.show_value(b), 0), next => pairs(a, rest, next))

def all(as: List<&2, A.CypherValue>, t: Tally) -> IO(Tally):
  match as:
    case Nil{}:
      IO.pure(Tally, t)
    case +a <> rest:
      IO.bind(Tally, Tally, each(of_one(lit(a)), t, S.show_value(a), 100), next => IO.bind(Tally, Tally, pairs(a, samples(), next), after => all(rest, after)))

def line(t: Tally) -> String:
  tally{c, u, w} = t
  U32.show(c) ++ " compared, " ++ U32.show(u) ++ " undefined, " ++ U32.show(w) ++ " wrong"

def main() -> IO(Unit):
  IO.bind(Tally, Unit, all(samples(), tally{0, 0, 0}), t => IO.print(line(t)))
