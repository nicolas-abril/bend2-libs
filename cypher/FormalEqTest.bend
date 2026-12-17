# FormalEq.bend's semantics against the evaluator, on every pair of 264
# values (66, and each in three lists): wherever v_eq, v_neq or v_in defines
# a value, E.apply_binary must return it. Compile and run (bend FormalEqTest.bend -o t && ./t): the
# answer is, for =, <> and IN in turn, (pairs, of which defined, of which the
# evaluator disagrees, the first disagreement's position + 1).
import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./FormalEq.bend as S

type Tally is Data:
  tally{seen: U32, defined: U32, wrong: U32, first: U32}

type Report is Data:
  report{eq: Tally, neq: Tally, in: Tally}

def str(s: String) -> A.CypherValue:
  A.cypher_string{s}

def pair(k: String, v: A.CypherValue) -> A.CypherMapEntry:
  A.cypher_map_entry{k, v}

def node(id: String) -> A.CypherValue:
  A.cypher_node{A.cypher_node_value{id, ["L"], [pair("p", A.int(1))]}}

# the same id as node(id), other labels and properties
def node2(id: String) -> A.CypherValue:
  A.cypher_node{A.cypher_node_value{id, Nil{}, Nil{}}}

def rel(id: String) -> A.CypherValue:
  A.cypher_relationship{A.cypher_relationship_value{id, "T", "n1", "n2", Nil{}}}

def scalars() -> List<&2, A.CypherValue>:
  [
    A.cypher_null{},
    A.cypher_bool{True{}},
    A.cypher_bool{False{}},
    A.int(1),
    A.int(2),
    A.neg_int(1),
    A.i64(1, 1),
    A.cypher_float{FL.one()},
    A.cypher_float{FL.nan()},
    str("a"),
    str("b"),
    str(""),
    A.cypher_bytes{[1, 2]},
    A.cypher_date{A.cypher_ymd{2020, 1, 2}},
    A.cypher_point{"p"},
    node("n1"),
    node2("n1"),
    node("n2"),
    rel("n1"),
    rel("r2"),
  ]

def composites() -> List<&2, A.CypherValue>:
  [
    A.cypher_list{Nil{}},
    A.cypher_list{[A.int(1)]},
    A.cypher_list{[A.int(2)]},
    A.cypher_list{[A.cypher_null{}]},
    A.cypher_list{[str("a")]},
    A.cypher_list{[A.int(1), A.int(2)]},
    A.cypher_list{[A.int(1), A.cypher_null{}]},
    A.cypher_list{[A.int(2), A.cypher_null{}]},
    A.cypher_list{[A.cypher_null{}, A.int(2)]},
    A.cypher_list{[A.int(1), str("a")]},
    A.cypher_list{[A.int(1), A.int(2), A.int(1)]},
    A.cypher_list{[A.cypher_list{Nil{}}]},
    A.cypher_list{[A.cypher_list{[A.int(1)]}, A.cypher_list{[A.cypher_null{}]}]},
    A.cypher_list{[A.cypher_list{[A.int(1)]}, A.cypher_list{[A.int(1)]}]},
    A.cypher_list{[A.cypher_map{[pair("a", A.int(1))]}, A.int(1)]},
    A.cypher_list{[A.cypher_float{FL.one()}]},
    A.cypher_list{[node("n1"), rel("r2")]},
    A.cypher_map{Nil{}},
    A.cypher_map{[pair("a", A.int(1))]},
    A.cypher_map{[pair("a", A.int(2))]},
    A.cypher_map{[pair("b", A.int(1))]},
    A.cypher_map{[pair("a", A.cypher_null{})]},
    A.cypher_map{[pair("a", A.int(1)), pair("b", A.int(2))]},
    A.cypher_map{[pair("b", A.int(2)), pair("a", A.int(1))]},
    A.cypher_map{[pair("b", A.int(1)), pair("a", A.int(2))]},
    A.cypher_map{[pair("a", A.int(1)), pair("c", A.int(2))]},
    A.cypher_map{[pair("a", A.int(1)), pair("b", A.cypher_null{})]},
    A.cypher_map{[pair("b", A.cypher_null{}), pair("a", A.int(2))]},
    A.cypher_map{[pair("a", A.int(1)), pair("b", str("x"))]},
    A.cypher_map{[pair("a", A.int(1)), pair("a", A.int(1))]},
    A.cypher_map{[pair("a", A.int(1)), pair("a", A.int(2))]},
    A.cypher_map{[pair("a", A.int(1)), pair("b", A.int(2)), pair("c", A.cypher_list{[A.int(1)]})]},
    A.cypher_map{[pair("c", A.cypher_list{[A.int(1)]}), pair("a", A.int(1)), pair("b", A.int(2))]},
    A.cypher_map{[pair("c", A.cypher_list{[A.cypher_null{}]}), pair("b", A.int(2)), pair("a", A.int(1))]},
    A.cypher_map{[pair("m", A.cypher_map{[pair("a", A.int(1)), pair("b", A.int(2))]})]},
    A.cypher_map{[pair("m", A.cypher_map{[pair("b", A.int(2)), pair("a", A.int(1))]})]},
    A.cypher_map{[pair("m", A.cypher_map{[pair("b", A.int(2)), pair("a", A.cypher_null{})]})]},
    A.cypher_path{[node("n1")]},
    A.cypher_path{[node2("n1")]},
    A.cypher_path{[node("n2")]},
    A.cypher_path{[node("n1"), rel("r2"), node("n2")]},
    A.cypher_path{[node("n1"), rel("n1"), node("n2")]},
    A.cypher_path{[node("n1"), rel("r2"), node("n1")]},
    A.cypher_path{[rel("n1")]},
    A.cypher_path{[A.int(1)]},
    A.cypher_path{Nil{}},
  ]

# lists of the values above, for IN
def wrapped(xs: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match xs:
    case Nil{}:
      Nil{}
    case +x <> rest:
      A.cypher_list{[x]} <> A.cypher_list{[A.int(1), x]} <> A.cypher_list{[x, A.cypher_null{}]} <> wrapped(rest)

def values() -> List<&2, A.CypherValue>:
  List.append(&2, A.CypherValue, scalars(), List.append(&2, A.CypherValue, composites(), wrapped(List.append(&2, A.CypherValue, scalars(), composites()))))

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

def spec_of(+op: U32, +a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  Bool.pick(Maybe<&2, A.CypherValue>, U32.is_eq(op, 0), S.v_eq(a, b), Bool.pick(Maybe<&2, A.CypherValue>, U32.is_eq(op, 1), S.v_neq(a, b), S.v_in(a, b)))

def op_of(+op: U32) -> A.CypherBinaryOp:
  Bool.pick(A.CypherBinaryOp, U32.is_eq(op, 0), A.binary_eq{}, Bool.pick(A.CypherBinaryOp, U32.is_eq(op, 1), A.binary_neq{}, A.binary_in{}))

def row(+op: U32, +a: A.CypherValue, bs: List<&2, A.CypherValue>, t: Tally) -> Tally:
  match bs:
    case Nil{}:
      t
    case +b <> rest:
      match t:
        case tally{+seen, known, wrong, +first}:
          +ok = agrees(spec_of(op, a, b), E.apply_binary(op_of(op), a, b))
          +bad = Bool.pick(U32, ok, 0, 1)
          row(op, a, rest, tally{U32.add(seen, 1), U32.add(known, defined(spec_of(op, a, b))), U32.add(wrong, bad),
            Bool.pick(U32, Bool.and(U32.is_eq(first, 0), U32.is_eq(bad, 1)), U32.add(seen, 1), first)})

def run(+op: U32, xs: List<&2, A.CypherValue>, +ys: List<&2, A.CypherValue>, t: Tally) -> Tally:
  match xs:
    case Nil{}:
      t
    case x <> rest:
      run(op, rest, ys, row(op, x, ys, t))

def main() -> Report:
  report{run(0, values(), values(), tally{0, 0, 0, 0}), run(1, values(), values(), tally{0, 0, 0, 0}), run(2, values(), values(), tally{0, 0, 0, 0})}
