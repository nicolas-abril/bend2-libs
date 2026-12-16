# Formal.bend's semantics against the evaluator, on every expression of two
# levels over a few atoms: wherever sem defines a value, the evaluator must
# return it. Compile and run (bend FormalTest.bend -o t && ./t): the answer is
# (expressions, of which defined, of which the evaluator disagrees, the
# first disagreement's position + 1).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Formal.bend as F

type Tally is Data:
  tally{seen: U32, defined: U32, wrong: U32, first: U32}

def record() -> List<&2, R.CypherBinding>:
  [
    R.cypher_binding{"t", A.cypher_bool{True{}}},
    R.cypher_binding{"n", A.cypher_null{}},
    R.cypher_binding{"m", A.cypher_map{[A.cypher_map_entry{"a", A.cypher_bool{False{}}}, A.cypher_map_entry{"b", A.cypher_null{}}]}},
    R.cypher_binding{"t", A.cypher_bool{False{}}},
    R.cypher_binding{"v", A.cypher_node{A.cypher_node_value{"n0", ["L"], [A.cypher_map_entry{"a", A.int(7)}]}}},
    R.cypher_binding{"d", A.cypher_node{A.cypher_node_value{"deleted:n1", ["L"], [A.cypher_map_entry{"a", A.int(7)}]}}},
    R.cypher_binding{"r", A.cypher_relationship{A.cypher_relationship_value{"r0", "K", "n0", "n0", [A.cypher_map_entry{"b", A.cypher_string{"s"}}]}}},
  ]

def atoms() -> List<&2, A.CypherExpr>:
  [
    A.expr_literal{A.cypher_null{}},
    A.expr_literal{A.cypher_bool{True{}}},
    A.expr_literal{A.cypher_bool{False{}}},
    A.expr_literal{A.int(1)},
    A.expr_literal{A.cypher_string{"a"}},
    A.expr_literal{A.cypher_string{"ab"}},
    A.expr_literal{A.int(0)},
    A.expr_literal{A.cypher_list{[A.int(1), A.cypher_null{}, A.cypher_string{"a"}]}},
    A.expr_variable{"t"},
    A.expr_variable{"n"},
    A.expr_variable{"m"},
    A.expr_variable{"q"},
    A.expr_variable{"v"},
    A.expr_variable{"d"},
    A.expr_variable{"r"},
    A.expr_list{Nil{}},
    A.expr_map{Nil{}},
    A.expr_function{"rand", Nil{}, False{}},
    A.expr_function{"pi", Nil{}, False{}},
  ]

# the expressions with x under one operator
def unaries(+x: A.CypherExpr) -> List<&2, A.CypherExpr>:
  [
    A.expr_unary{A.unary_not{}, x},
    A.expr_binary{A.binary_is_null{}, x, A.expr_literal{A.cypher_null{}}},
    A.expr_binary{A.binary_is_not_null{}, x, A.expr_literal{A.cypher_null{}}},
    A.expr_property{x, "a"},
    A.expr_property{x, "b"},
    A.expr_property{x, "z"},
    A.expr_list{[x]},
    A.expr_function{"size", [x], False{}},
    A.expr_function{"toString", [x], False{}},
  ]

# the expressions with x and y under one operator
def binaries(+x: A.CypherExpr, +y: A.CypherExpr) -> List<&2, A.CypherExpr>:
  [
    A.expr_binary{A.binary_or{}, x, y},
    A.expr_binary{A.binary_and{}, x, y},
    A.expr_binary{A.binary_xor{}, x, y},
    A.expr_binary{A.binary_eq{}, x, y},
    A.expr_binary{A.binary_neq{}, x, y},
    A.expr_binary{A.binary_in{}, x, y},
    A.expr_binary{A.binary_lt{}, x, y},
    A.expr_binary{A.binary_ge{}, x, y},
    A.expr_binary{A.binary_starts_with{}, x, y},
    A.expr_binary{A.binary_contains{}, x, y},
    A.expr_index{x, y},
    A.expr_slice{x, Some{y}, None{}, None{}},
    A.expr_slice{x, Some{A.expr_literal{A.int(0)}}, Some{y}, None{}},
    A.expr_list{[x, y]},
    A.expr_list{[x, y, x]},
    A.expr_function{"coalesce", [x, y], False{}},
    A.expr_map{[A.cypher_map_entry_expr{"a", x}, A.cypher_map_entry_expr{"b", y}]},
    A.expr_map{[A.cypher_map_entry_expr{"b", x}, A.cypher_map_entry_expr{"a", y}, A.cypher_map_entry_expr{"c", x}]},
    A.expr_map{[A.cypher_map_entry_expr{"a", x}, A.cypher_map_entry_expr{"a", y}]},
  ]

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

# the atoms and every expression of one operator over them
def level1() -> List<&2, A.CypherExpr>:
  all_binaries(atoms(), atoms(), all_unaries(atoms(), atoms()))

# one more operator: over level 1, and between level 1 and a few atoms
# the atoms level 2 pairs with level 1
def few() -> List<&2, A.CypherExpr>:
  [
    A.expr_literal{A.cypher_null{}},
    A.expr_literal{A.cypher_bool{True{}}},
    A.expr_literal{A.int(1)},
    A.expr_literal{A.cypher_string{"a"}},
    A.expr_literal{A.cypher_list{[A.int(1), A.cypher_null{}, A.cypher_string{"a"}]}},
    A.expr_variable{"m"},
  ]

def level2() -> List<&2, A.CypherExpr>:
  all_binaries(few(), level1(), all_binaries(level1(), few(), all_unaries(level1(), level1())))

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

def run(es: List<&2, A.CypherExpr>, +t: Tally) -> Tally:
  match es:
    case Nil{}:
      t
    case +e <> rest:
      match t:
        case tally{+seen, known, wrong, +first}:
          +ok = agrees(F.sem(e, R.empty_database(), record()), E.eval_default(e, R.empty_database(), record(), Nil{}))
          +bad = Bool.pick(U32, ok, 0, 1)
          run(rest, tally{U32.add(seen, 1), U32.add(known, defined(F.sem(e, R.empty_database(), record()))), U32.add(wrong, bad),
            Bool.pick(U32, Bool.and(U32.is_eq(first, 0), U32.is_eq(bad, 1)), U32.add(seen, 1), first)})

def main() -> Tally:
  run(level2(), tally{0, 0, 0, 0})
