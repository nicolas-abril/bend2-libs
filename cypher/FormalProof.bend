# The proof of FormalLaws.bend: the evaluator's answer to an expression is the
# one Formal.bend gives. The main theorem, right_go, is a structural recursion
# on the expression as both the semantics and the evaluator are; its case
# analysis (between "gen" and "end") is tools/formal_gen.py's. The operators on
# values are proved in Formal{Eq,Order,Arith,Index,Strings}Proof.bend.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Temporal.bend as T
import ./Word64.bend as W
import ./ExprEval.bend as E
import ./PatternExprEval.bend as PX
import ./Outcome.bend as O
import ./Formal.bend as F
import ./FormalEq.bend as FQ
import ./FormalIndex.bend as FI
import ./FormalOrder.bend as FO
import ./FormalStrings.bend as FS
import ./FormalArith.bend as FA
import ./FormalEqProof.bend as PQ
import ./FormalOrderProof.bend as PO
import ./FormalArithProof.bend as PA
import ./FormalIndexProof.bend as PI
import ./FormalStringsProof.bend as PS
import ./FormalFunctionsProof.bend as PF
import ./SpecFunctions.bend as SF
import ./FormalLaws.bend as L

# --- Outcomes ---------------------------------------------------------------------

def disc(P: Type, o: O.Outcome) -> Type:
  match o:
    case O.gives{_}:
      Unit
    case _:
      P

# a value is no error
def clash(P: Type, -w: A.CypherValue, -c: String, e: {O.gives{w} == O.fails{c} : O.Outcome}) -> P:
  %e : disc(P, _)
  Unit{}

def told_right(x: R.CypherEval<A.CypherValue>) -> O.Right(O.told(x), x):
  match x:
    case R.eval_ok{v}:
      {==}
    case R.eval_error{e}:
      {==}

# f of a value, k of the evaluator's
def on_right(
  o: O.Outcome,
  g: R.CypherEval<A.CypherValue>,
  h: O.Right(o, g),
  f: A.CypherValue -> O.Outcome,
  k: A.CypherValue -> R.CypherEval<A.CypherValue>,
  hf: @v: A.CypherValue -> O.Right(f(v), k(v))
) -> O.Right(O.on(o, f), R.eval_bind(A.CypherValue, A.CypherValue, g, k)):
  match o g:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : O.Right(f(v), R.eval_bind(A.CypherValue, A.CypherValue, _, k))
      hf(v)
    case O.fails{c} R.eval_error{e}:
      h
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(O.fails{c}, k(w)), w, c, h)

# rows a question answers
def rows_right(
  r: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  -f: List<&2, List<&2, R.CypherBinding>> -> O.Outcome,
  -k: List<&2, List<&2, R.CypherBinding>> -> R.CypherEval<A.CypherValue>,
  hf: @rows: List<&2, List<&2, R.CypherBinding>> -> O.Right(f(rows), k(rows))
) -> O.Right(F.on_rows(r, f), R.eval_bind(List<&2, List<&2, R.CypherBinding>>, A.CypherValue, r, k)):
  match r:
    case R.eval_error{e}:
      {==}
    case R.eval_ok{rows}:
      hf(rows)

def exists_right(r: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>) -> O.Right(F.v_exists(r), E.rows_exist(r)):
  match r:
    case R.eval_error{e}:
      {==}
    case R.eval_ok{Nil{}}:
      {==}
    case R.eval_ok{_ <> _}:
      {==}

def how_many_ok(rows: List<&2, List<&2, R.CypherBinding>>) -> {R.runtime_list_length(List<&2, R.CypherBinding>, rows) == F.how_many(rows) : U32}:
  match rows:
    case Nil{}:
      {==}
    case _ <> rest:
      Equal.cong(U32, U32, n => U32.add(1, n), R.runtime_list_length(List<&2, R.CypherBinding>, rest), F.how_many(rest), how_many_ok(rest))

def count_right(r: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>) -> O.Right(F.v_count(r), E.rows_count(r)):
  match r:
    case R.eval_error{e}:
      {==}
    case R.eval_ok{+rows}:
      Equal.cong(U32, R.CypherEval<A.CypherValue>, n => R.eval_ok{A.int(n)}, R.runtime_list_length(List<&2, R.CypherBinding>, rows), F.how_many(rows), how_many_ok(rows))

# --- Names --------------------------------------------------------------------------

def get_ok(+name: String, u: List<&2, R.CypherBinding>) -> {R.env_get(name, u) == F.record_get(name, u) : Maybe<&2, A.CypherValue>}:
  match u:
    case Nil{}:
      {==}
    case R.cypher_binding{key, value} <> +rest:
      Equal.cong(Maybe<&2, A.CypherValue>, Maybe<&2, A.CypherValue>, x => Bool.pick(Maybe<&2, A.CypherValue>, String.eq(name, key), Some{value}, x), R.env_get(name, rest), F.record_get(name, rest), get_ok(name, rest))

def given_right(m: Maybe<&2, A.CypherValue>, +e: R.CypherRuntimeError) -> O.Right(F.given(m, R.error_category(e)), E.bound_value(m, e)):
  match m:
    case None{}:
      {==}
    case Some{v}:
      {==}

def variable_right(+name: String, +u: List<&2, R.CypherBinding>) -> O.Right(F.given(F.record_get(name, u), "SyntaxError"), E.bound_value(R.env_get(name, u), R.runtime_unbound_variable{name})):
  %get_ok(name, u) : O.Right(F.given(_, "SyntaxError"), E.bound_value(R.env_get(name, u), R.runtime_unbound_variable{name}))
  given_right(R.env_get(name, u), R.runtime_unbound_variable{name})

def parameter_right(+name: String, +p: List<&2, R.CypherBinding>) -> O.Right(F.given(F.record_get(name, p), "ParameterMissing"), E.bound_value(R.env_get(name, p), R.runtime_missing_parameter{name})):
  %get_ok(name, p) : O.Right(F.given(_, "ParameterMissing"), E.bound_value(R.env_get(name, p), R.runtime_missing_parameter{name}))
  given_right(R.env_get(name, p), R.runtime_missing_parameter{name})

# --- Values: NOT, IS NULL, properties, labels, elements ---------------------------------

def not_right(+a: A.CypherValue) -> O.Right(F.v_not(a), E.apply_unary(A.unary_not{}, a)):
  # gen: not_cases
  match a:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{True{}}:
      {==}
    case A.cypher_bool{False{}}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def unary_right(op: A.CypherUnaryOp, +a: A.CypherValue) -> O.Right(F.v_unary(op, a), E.apply_unary(op, a)):
  match op:
    case A.unary_not{}:
      not_right(a)
    case A.unary_plus{}:
      PA.plus_right(a)
    case A.unary_minus{}:
      PA.minus_right(a)

def is_null_right(+a: A.CypherValue) -> O.Right(F.v_is_null(a), R.eval_ok{A.cypher_bool{E.is_null(a)}}):
  # gen: is_null_cases
  match a:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def is_not_null_right(+a: A.CypherValue) -> O.Right(F.v_is_not_null(a), R.eval_ok{A.cypher_bool{Bool.not(E.is_null(a))}}):
  # gen: is_not_null_cases
  match a:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def entry_step(c: Bool, +value: A.CypherValue, +g: Maybe<&2, A.CypherValue>, +v: A.CypherValue, ih: {E.value_or_null(g) == v : A.CypherValue}) -> {E.value_or_null(Bool.pick(Maybe<&2, A.CypherValue>, c, Some{value}, g)) == Bool.pick(A.CypherValue, c, value, v) : A.CypherValue}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih

def entry_ok(+k: String, entries: List<&2, A.CypherMapEntry>) -> {E.value_or_null(R.map_get(k, entries)) == F.entry(k, entries) : A.CypherValue}:
  match entries:
    case Nil{}:
      {==}
    case A.cypher_map_entry{key, value} <> +rest:
      entry_step(String.eq(k, key), value, R.map_get(k, rest), F.entry(k, rest), entry_ok(k, rest))

def alive_right(deleted: Bool, +x: A.CypherValue) -> O.Right(Bool.pick(O.Outcome, deleted, O.fails{"EntityNotFound"}, O.gives{x}), Bool.pick(R.CypherEval<A.CypherValue>, deleted, E.deleted_entity_access(), R.eval_ok{x})):
  match deleted:
    case True{}:
      {==}
    case False{}:
      {==}

def entity_right(+id: String, +k: String, +entries: List<&2, A.CypherMapEntry>) -> O.Right(F.alive(id, F.entry(k, entries)), Bool.pick(R.CypherEval<A.CypherValue>, String.starts_with(id, "deleted:"), E.deleted_entity_access(), R.eval_ok{E.value_or_null(R.map_get(k, entries))})):
  %entry_ok(k, entries) : O.Right(F.alive(id, _), Bool.pick(R.CypherEval<A.CypherValue>, String.starts_with(id, "deleted:"), E.deleted_entity_access(), R.eval_ok{E.value_or_null(R.map_get(k, entries))}))
  alive_right(String.starts_with(id, "deleted:"), E.value_or_null(R.map_get(k, entries)))

def component_right(m: Maybe<&2, A.CypherValue>) -> O.Right(F.component(m), R.eval_ok{E.value_or_null(m)}):
  match m:
    case None{}:
      Unit{}
    case Some{v}:
      {==}

def key_right(+a: A.CypherValue, +k: String) -> O.Right(F.v_key(a, k), E.property_value(a, k)):
  # gen: key_cases
  match a:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      component_right(T.temporal_property(A.cypher_date{x0}, k))
    case A.cypher_time{+x0, +x1}:
      component_right(T.temporal_property(A.cypher_time{x0, x1}, k))
    case A.cypher_local_time{+x0}:
      component_right(T.temporal_property(A.cypher_local_time{x0}, k))
    case A.cypher_local_datetime{+x0, +x1}:
      component_right(T.temporal_property(A.cypher_local_datetime{x0, x1}, k))
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      component_right(T.temporal_property(A.cypher_datetime{x0, x1, x2, x3}, k))
    case A.cypher_duration{+x0}:
      component_right(T.temporal_property(A.cypher_duration{x0}, k))
    case A.cypher_point{+x0}:
      Unit{}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      Equal.cong(A.CypherValue, R.CypherEval<A.CypherValue>, v => R.eval_ok{v}, E.value_or_null(R.map_get(k, x0)), F.entry(k, x0), entry_ok(k, x0))
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      entity_right(x0, k, x2)
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      entity_right(x0, k, x4)
    case A.cypher_path{+x0}:
      {==}
  # end

def contains_step(c: Bool, +x: Bool, +y: Bool, ih: {x == y : Bool}) -> {List.any.if(u => x, c) == Bool.pick(Bool, c, True{}, y) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih

def contains_ok(+label: String, labels: List<&2, String>) -> {List.contains(~String, ~String.eq, labels, label) == F.one_of(label, labels) : Bool}:
  match labels:
    case Nil{}:
      {==}
    case other <> +rest:
      contains_step(String.eq(other, label), List.contains(~String, ~String.eq, rest, label), F.one_of(label, rest), contains_ok(label, rest))

def label_right(+a: A.CypherValue, +label: String) -> O.Right(F.v_label(a, label), E.apply_label_test(a, label)):
  # gen: label_cases
  match a:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      %contains_ok(label, x1) : O.Right(F.alive(x0, A.cypher_bool{_}), Bool.pick(R.CypherEval<A.CypherValue>, String.starts_with(x0, "deleted:"), E.deleted_entity_access(), R.eval_ok{A.cypher_bool{List.contains(~String, ~String.eq, x1, label)}}))
      alive_right(String.starts_with(x0, "deleted:"), A.cypher_bool{List.contains(~String, ~String.eq, x1, label)})
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def element_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(F.v_element(a, b), E.apply_index(b, a)):
  # gen: element_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_bool{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_integer{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_float{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_string{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_bytes{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_date{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_time{x0, x1}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_local_time{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_local_datetime{x0, x1}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_datetime{x0, x1, x2, x3}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_duration{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_point{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          PI.index_right(x0, b)
        case A.cypher_bool{+y0}:
          PI.index_right(x0, b)
        case A.cypher_integer{+y0}:
          PI.index_right(x0, b)
        case A.cypher_float{+y0}:
          PI.index_right(x0, b)
        case A.cypher_string{+y0}:
          PI.index_right(x0, b)
        case A.cypher_bytes{+y0}:
          PI.index_right(x0, b)
        case A.cypher_date{+y0}:
          PI.index_right(x0, b)
        case A.cypher_time{+y0, +y1}:
          PI.index_right(x0, b)
        case A.cypher_local_time{+y0}:
          PI.index_right(x0, b)
        case A.cypher_local_datetime{+y0, +y1}:
          PI.index_right(x0, b)
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          PI.index_right(x0, b)
        case A.cypher_duration{+y0}:
          PI.index_right(x0, b)
        case A.cypher_point{+y0}:
          PI.index_right(x0, b)
        case A.cypher_list{+y0}:
          PI.index_right(x0, b)
        case A.cypher_map{+y0}:
          PI.index_right(x0, b)
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          PI.index_right(x0, b)
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          PI.index_right(x0, b)
        case A.cypher_path{+y0}:
          PI.index_right(x0, b)
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_map{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_node{A.cypher_node_value{x0, x1, x2}}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          key_right(A.cypher_path{x0}, y0)
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end

# --- AND, OR, XOR ---------------------------------------------------------------

def true_and_right(+y: A.CypherValue) -> O.Right(F.true_and(y), E.apply_binary(A.binary_and{}, A.cypher_bool{True{}}, y)):
  # gen: true_and_cases
  match y:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def null_and_right(+y: A.CypherValue) -> O.Right(F.null_and(y), E.apply_binary(A.binary_and{}, A.cypher_null{}, y)):
  # gen: null_and_cases
  match y:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{True{}}:
      {==}
    case A.cypher_bool{False{}}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def false_or_right(+y: A.CypherValue) -> O.Right(F.true_and(y), E.apply_binary(A.binary_or{}, A.cypher_bool{False{}}, y)):
  # gen: false_or_cases
  match y:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def null_or_right(+y: A.CypherValue) -> O.Right(F.null_or(y), E.apply_binary(A.binary_or{}, A.cypher_null{}, y)):
  # gen: null_or_cases
  match y:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{True{}}:
      {==}
    case A.cypher_bool{False{}}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def xor_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(F.v_xor(a, b), E.apply_binary(A.binary_xor{}, a, b)):
  # gen: xor_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{True{}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{False{}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end

# a AND b, a its value and b the right operand's outcome
def and_value(+a: A.CypherValue, b: O.Outcome, g: R.CypherEval<A.CypherValue>, h: O.Right(b, g)) -> O.Right(F.conj(a, b), E.and_left(R.eval_ok{a}, lv => R.eval_bind(A.CypherValue, A.CypherValue, g, rv => E.apply_binary(A.binary_and{}, lv, rv)))):
  # gen: and_cases
  match a:
    case A.cypher_null{}:
      on_right(b, g, h, F.null_and, rv => E.apply_binary(A.binary_and{}, A.cypher_null{}, rv), y => null_and_right(y))
    case A.cypher_bool{True{}}:
      on_right(b, g, h, F.true_and, rv => E.apply_binary(A.binary_and{}, A.cypher_bool{True{}}, rv), y => true_and_right(y))
    case A.cypher_bool{False{}}:
      {==}
    case A.cypher_integer{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_integer{x0}, rv), y => {==})
    case A.cypher_float{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_float{x0}, rv), y => {==})
    case A.cypher_string{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_string{x0}, rv), y => {==})
    case A.cypher_bytes{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_bytes{x0}, rv), y => {==})
    case A.cypher_date{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_date{x0}, rv), y => {==})
    case A.cypher_time{+x0, +x1}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_time{x0, x1}, rv), y => {==})
    case A.cypher_local_time{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_local_time{x0}, rv), y => {==})
    case A.cypher_local_datetime{+x0, +x1}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_local_datetime{x0, x1}, rv), y => {==})
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}, rv), y => {==})
    case A.cypher_duration{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_duration{x0}, rv), y => {==})
    case A.cypher_point{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_point{x0}, rv), y => {==})
    case A.cypher_list{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_list{x0}, rv), y => {==})
    case A.cypher_map{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_map{x0}, rv), y => {==})
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_node{A.cypher_node_value{x0, x1, x2}}, rv), y => {==})
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}}, rv), y => {==})
    case A.cypher_path{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_and{}, A.cypher_path{x0}, rv), y => {==})
  # end

def or_value(+a: A.CypherValue, b: O.Outcome, g: R.CypherEval<A.CypherValue>, h: O.Right(b, g)) -> O.Right(F.disj(a, b), E.or_left(R.eval_ok{a}, lv => R.eval_bind(A.CypherValue, A.CypherValue, g, rv => E.apply_binary(A.binary_or{}, lv, rv)))):
  # gen: or_cases
  match a:
    case A.cypher_null{}:
      on_right(b, g, h, F.null_or, rv => E.apply_binary(A.binary_or{}, A.cypher_null{}, rv), y => null_or_right(y))
    case A.cypher_bool{True{}}:
      {==}
    case A.cypher_bool{False{}}:
      on_right(b, g, h, F.true_and, rv => E.apply_binary(A.binary_or{}, A.cypher_bool{False{}}, rv), y => false_or_right(y))
    case A.cypher_integer{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_integer{x0}, rv), y => {==})
    case A.cypher_float{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_float{x0}, rv), y => {==})
    case A.cypher_string{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_string{x0}, rv), y => {==})
    case A.cypher_bytes{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_bytes{x0}, rv), y => {==})
    case A.cypher_date{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_date{x0}, rv), y => {==})
    case A.cypher_time{+x0, +x1}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_time{x0, x1}, rv), y => {==})
    case A.cypher_local_time{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_local_time{x0}, rv), y => {==})
    case A.cypher_local_datetime{+x0, +x1}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_local_datetime{x0, x1}, rv), y => {==})
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}, rv), y => {==})
    case A.cypher_duration{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_duration{x0}, rv), y => {==})
    case A.cypher_point{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_point{x0}, rv), y => {==})
    case A.cypher_list{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_list{x0}, rv), y => {==})
    case A.cypher_map{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_map{x0}, rv), y => {==})
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_node{A.cypher_node_value{x0, x1, x2}}, rv), y => {==})
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}}, rv), y => {==})
    case A.cypher_path{+x0}:
      on_right(b, g, h, _ => O.type_error(), rv => E.apply_binary(A.binary_or{}, A.cypher_path{x0}, rv), y => {==})
  # end

def and_right(
  o: O.Outcome,
  g: R.CypherEval<A.CypherValue>,
  h: O.Right(o, g),
  +b: O.Outcome,
  +gb: R.CypherEval<A.CypherValue>,
  hb: O.Right(b, gb)
) -> O.Right(O.on(o, a => F.v_binary(A.binary_and{}, a, b)), E.and_left(g, lv => R.eval_bind(A.CypherValue, A.CypherValue, gb, rv => E.apply_binary(A.binary_and{}, lv, rv)))):
  match o g:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : O.Right(F.conj(v, b), E.and_left(_, lv => R.eval_bind(A.CypherValue, A.CypherValue, gb, rv => E.apply_binary(A.binary_and{}, lv, rv))))
      and_value(v, b, gb, hb)
    case O.fails{c} R.eval_error{e}:
      h
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(O.fails{c}, E.and_left(R.eval_ok{w}, lv => R.eval_bind(A.CypherValue, A.CypherValue, gb, rv => E.apply_binary(A.binary_and{}, lv, rv)))), w, c, h)

def or_right(
  o: O.Outcome,
  g: R.CypherEval<A.CypherValue>,
  h: O.Right(o, g),
  +b: O.Outcome,
  +gb: R.CypherEval<A.CypherValue>,
  hb: O.Right(b, gb)
) -> O.Right(O.on(o, a => F.v_binary(A.binary_or{}, a, b)), E.or_left(g, lv => R.eval_bind(A.CypherValue, A.CypherValue, gb, rv => E.apply_binary(A.binary_or{}, lv, rv)))):
  match o g:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : O.Right(F.disj(v, b), E.or_left(_, lv => R.eval_bind(A.CypherValue, A.CypherValue, gb, rv => E.apply_binary(A.binary_or{}, lv, rv))))
      or_value(v, b, gb, hb)
    case O.fails{c} R.eval_error{e}:
      h
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(O.fails{c}, E.or_left(R.eval_ok{w}, lv => R.eval_bind(A.CypherValue, A.CypherValue, gb, rv => E.apply_binary(A.binary_or{}, lv, rv)))), w, c, h)

# --- Slices -------------------------------------------------------------------------

# a bound's value: an integer, null, else a TypeError
def bound_value(
  +v: A.CypherValue,
  f: FI.Bound -> O.Outcome,
  k: E.CypherSliceBound -> R.CypherEval<A.CypherValue>,
  hf: @b: FI.Bound -> O.Right(f(b), k(PI.bound_of(b)))
) -> O.Right(F.on_bound(True{}, O.gives{v}, f), R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound(v), k)):
  # gen: bound_cases
  match v:
    case A.cypher_null{}:
      hf(FI.nowhere{})
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      hf(FI.at{Some{x0}})
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def bound_right(
  written: Bool,
  o: O.Outcome,
  g: R.CypherEval<A.CypherValue>,
  h: O.Right(o, g),
  f: FI.Bound -> O.Outcome,
  k: E.CypherSliceBound -> R.CypherEval<A.CypherValue>,
  hf: @b: FI.Bound -> O.Right(f(b), k(PI.bound_of(b)))
) -> O.Right(F.on_bound(written, o, f), R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(written, g), k)):
  match written o g:
    case False{} _ _:
      hf(FI.at{None{}})
    case True{} O.undefined{} _:
      Unit{}
    case True{} O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : O.Right(F.on_bound(True{}, O.gives{v}, f), R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(True{}, _), k))
      bound_value(v, f, k, hf)
    case True{} O.fails{c} R.eval_error{e}:
      h
    case True{} O.fails{c} R.eval_ok{w}:
      clash(O.Right(O.fails{c}, R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(True{}, R.eval_ok{w}), k)), w, c, h)

# --- Walks: the items of a list, a call, a map; the rows of a comprehension ---------

# the list a walk gives: the values so far (acc, newest first, and kept), then
# those of the rest
def glue(acc: List<&2, A.CypherValue>, kept: Maybe<&2, A.CypherValue>, o: O.Outcome) -> O.Outcome:
  F.on_list(o, ws => O.gives{A.cypher_list{List.reverse.go(&2, A.CypherValue, E.loop_push(kept, acc), ws)}})

def glue_nil(o: O.Outcome, -g: R.CypherEval<A.CypherValue>, h: O.Right(glue(Nil{}, None{}, o), g)) -> O.Right(o, g):
  # gen: glue_nil_cases
  match o:
    case O.undefined{}:
      h
    case O.fails{c}:
      h
    case O.gives{v}:
      match v:
        case A.cypher_null{}:
          h
        case A.cypher_bool{+x0}:
          h
        case A.cypher_integer{+x0}:
          h
        case A.cypher_float{+x0}:
          h
        case A.cypher_string{+x0}:
          h
        case A.cypher_bytes{+x0}:
          h
        case A.cypher_date{+x0}:
          h
        case A.cypher_time{+x0, +x1}:
          h
        case A.cypher_local_time{+x0}:
          h
        case A.cypher_local_datetime{+x0, +x1}:
          h
        case A.cypher_datetime{+x0, +x1, +x2, +x3}:
          h
        case A.cypher_duration{+x0}:
          h
        case A.cypher_point{+x0}:
          h
        case A.cypher_list{+x0}:
          h
        case A.cypher_map{+x0}:
          h
        case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
          h
        case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
          h
        case A.cypher_path{+x0}:
          h
  # end

# an item that gives v, before the rest
def glue_item(+v: A.CypherValue, sr: O.Outcome, +acc: List<&2, A.CypherValue>, +kept: Maybe<&2, A.CypherValue>, -g: R.CypherEval<A.CypherValue>, h: O.Right(glue(E.loop_push(kept, acc), Some{v}, sr), g)) -> O.Right(glue(acc, kept, F.cons(O.gives{v}, sr)), g):
  # gen: glue_item_cases
  match sr:
    case O.undefined{}:
      h
    case O.fails{c}:
      h
    case O.gives{v}:
      match v:
        case A.cypher_null{}:
          h
        case A.cypher_bool{+x0}:
          h
        case A.cypher_integer{+x0}:
          h
        case A.cypher_float{+x0}:
          h
        case A.cypher_string{+x0}:
          h
        case A.cypher_bytes{+x0}:
          h
        case A.cypher_date{+x0}:
          h
        case A.cypher_time{+x0, +x1}:
          h
        case A.cypher_local_time{+x0}:
          h
        case A.cypher_local_datetime{+x0, +x1}:
          h
        case A.cypher_datetime{+x0, +x1, +x2, +x3}:
          h
        case A.cypher_duration{+x0}:
          h
        case A.cypher_point{+x0}:
          h
        case A.cypher_list{+x0}:
          h
        case A.cypher_map{+x0}:
          h
        case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
          h
        case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
          h
        case A.cypher_path{+x0}:
          h
  # end

# a walk's next item: si the semantics', gi the evaluator's; F the evaluator's
# walk of the rest after it
def walk_item(
  si: O.Outcome,
  gi: R.CypherEval<A.CypherValue>,
  hi: O.Right(si, gi),
  +sr: O.Outcome,
  +acc: List<&2, A.CypherValue>,
  +kept: Maybe<&2, A.CypherValue>,
  F: R.CypherEval<Maybe<&2, A.CypherValue>> -> R.CypherEval<A.CypherValue>,
  ferr: @e: R.CypherRuntimeError -> {F(R.eval_error{e}) == R.eval_error{e} : R.CypherEval<A.CypherValue>},
  ih: @k: Maybe<&2, A.CypherValue> -> O.Right(glue(E.loop_push(kept, acc), k, sr), F(R.eval_ok{k}))
) -> O.Right(glue(acc, kept, F.cons(si, sr)), F(E.loop_keep(gi))):
  match si gi:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, gi, R.eval_ok{v}, hi) : O.Right(glue(acc, kept, F.cons(O.gives{v}, sr)), F(E.loop_keep(_)))
      glue_item(v, sr, acc, kept, F(R.eval_ok{Some{v}}), ih(Some{v}))
    case O.fails{c} R.eval_error{+e}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{e}), R.eval_error{e}, ferr(e)) : O.Right(O.fails{c}, _)
      hi
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(glue(acc, kept, O.fails{c}), F(E.loop_keep(R.eval_ok{w}))), w, c, hi)

def truth_value(
  +v: A.CypherValue,
  +sr: O.Outcome,
  +acc: List<&2, A.CypherValue>,
  +kept: Maybe<&2, A.CypherValue>,
  F: R.CypherEval<Maybe<&2, A.CypherValue>> -> R.CypherEval<A.CypherValue>,
  ferr: @e: R.CypherRuntimeError -> {F(R.eval_error{e}) == R.eval_error{e} : R.CypherEval<A.CypherValue>},
  ih: @k: Maybe<&2, A.CypherValue> -> O.Right(glue(E.loop_push(kept, acc), k, sr), F(R.eval_ok{k}))
) -> O.Right(glue(acc, kept, F.cons(O.on(O.gives{v}, F.a_truth), sr)), F(E.loop_truth(R.eval_ok{v}))):
  # gen: truth_value_cases
  match v:
    case A.cypher_null{}:
      walk_item(O.gives{A.cypher_null{}}, R.eval_ok{A.cypher_null{}}, {==}, sr, acc, kept, F, ferr, ih)
    case A.cypher_bool{+x0}:
      walk_item(O.gives{A.cypher_bool{x0}}, R.eval_ok{A.cypher_bool{x0}}, {==}, sr, acc, kept, F, ferr, ih)
    case A.cypher_integer{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_integer{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_integer{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_integer{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_float{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_float{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_float{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_float{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_string{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_string{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_string{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_string{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_bytes{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_bytes{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_bytes{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_bytes{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_date{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_date{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_date{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_date{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_time{+x0, +x1}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_time{x0, x1})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_time{x0, x1})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_time{x0, x1})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_local_time{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_local_time{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_local_time{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_local_time{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_local_datetime{x0, x1})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_local_datetime{x0, x1})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_local_datetime{x0, x1})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_datetime{x0, x1, x2, x3})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_datetime{x0, x1, x2, x3})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_datetime{x0, x1, x2, x3})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_duration{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_duration{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_duration{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_duration{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_point{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_point{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_point{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_point{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_list{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_list{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_list{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_list{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_map{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_map{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_map{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_map{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_node{A.cypher_node_value{x0, x1, x2}})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_node{A.cypher_node_value{x0, x1, x2}})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_node{A.cypher_node_value{x0, x1, x2}})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_path{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_path{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_path{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_path{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
  # end

# a quantifier's row: the predicate's truth
def walk_truth(
  sw: O.Outcome,
  gw: R.CypherEval<A.CypherValue>,
  hw: O.Right(sw, gw),
  +sr: O.Outcome,
  +acc: List<&2, A.CypherValue>,
  +kept: Maybe<&2, A.CypherValue>,
  F: R.CypherEval<Maybe<&2, A.CypherValue>> -> R.CypherEval<A.CypherValue>,
  ferr: @e: R.CypherRuntimeError -> {F(R.eval_error{e}) == R.eval_error{e} : R.CypherEval<A.CypherValue>},
  ih: @k: Maybe<&2, A.CypherValue> -> O.Right(glue(E.loop_push(kept, acc), k, sr), F(R.eval_ok{k}))
) -> O.Right(glue(acc, kept, F.cons(O.on(sw, F.a_truth), sr)), F(E.loop_truth(gw))):
  match sw gw:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, gw, R.eval_ok{v}, hw) : O.Right(glue(acc, kept, F.cons(O.on(O.gives{v}, F.a_truth), sr)), F(E.loop_truth(_)))
      truth_value(v, sr, acc, kept, F, ferr, ih)
    case O.fails{c} R.eval_error{+e}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{e}), R.eval_error{e}, ferr(e)) : O.Right(O.fails{c}, _)
      hw
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(glue(acc, kept, O.fails{c}), F(E.loop_truth(R.eval_ok{w}))), w, c, hw)

def kept_value(
  +v: A.CypherValue,
  sp: O.Outcome,
  gp: R.CypherEval<A.CypherValue>,
  hp: O.Right(sp, gp),
  +sr: O.Outcome,
  +acc: List<&2, A.CypherValue>,
  +kept: Maybe<&2, A.CypherValue>,
  F: R.CypherEval<Maybe<&2, A.CypherValue>> -> R.CypherEval<A.CypherValue>,
  ferr: @e: R.CypherRuntimeError -> {F(R.eval_error{e}) == R.eval_error{e} : R.CypherEval<A.CypherValue>},
  ih: @k: Maybe<&2, A.CypherValue> -> O.Right(glue(E.loop_push(kept, acc), k, sr), F(R.eval_ok{k}))
) -> O.Right(glue(acc, kept, F.kept(O.gives{v}, sp, sr)), F(E.loop_where(True{}, R.eval_ok{v}, _ => E.loop_keep(gp)))):
  # gen: kept_value_cases
  match v:
    case A.cypher_null{}:
      ih(None{})
    case A.cypher_bool{True{}}:
      walk_item(sp, gp, hp, sr, acc, kept, F, ferr, ih)
    case A.cypher_bool{False{}}:
      ih(None{})
    case A.cypher_integer{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_integer{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_integer{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_integer{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_float{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_float{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_float{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_float{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_string{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_string{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_string{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_string{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_bytes{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_bytes{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_bytes{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_bytes{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_date{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_date{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_date{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_date{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_time{+x0, +x1}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_time{x0, x1})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_time{x0, x1})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_time{x0, x1})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_local_time{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_local_time{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_local_time{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_local_time{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_local_datetime{x0, x1})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_local_datetime{x0, x1})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_local_datetime{x0, x1})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_datetime{x0, x1, x2, x3})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_datetime{x0, x1, x2, x3})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_datetime{x0, x1, x2, x3})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_duration{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_duration{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_duration{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_duration{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_point{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_point{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_point{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_point{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_list{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_list{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_list{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_list{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_map{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_map{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_map{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_map{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_node{A.cypher_node_value{x0, x1, x2}})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_node{A.cypher_node_value{x0, x1, x2}})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_node{A.cypher_node_value{x0, x1, x2}})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
    case A.cypher_path{+x0}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_path{x0})}}), R.eval_error{R.runtime_non_boolean{R.value_type(A.cypher_path{x0})}}, ferr(R.runtime_non_boolean{R.value_type(A.cypher_path{x0})})) : O.Right(O.fails{"TypeError"}, _)
      {==}
  # end

# a comprehension's row: kept when its WHERE (written or not) is true
def walk_kept(
  written: Bool,
  sw: O.Outcome,
  gw: R.CypherEval<A.CypherValue>,
  hw: O.Right(sw, gw),
  sp: O.Outcome,
  gp: R.CypherEval<A.CypherValue>,
  hp: O.Right(sp, gp),
  +sr: O.Outcome,
  +acc: List<&2, A.CypherValue>,
  +kept: Maybe<&2, A.CypherValue>,
  F: R.CypherEval<Maybe<&2, A.CypherValue>> -> R.CypherEval<A.CypherValue>,
  ferr: @e: R.CypherRuntimeError -> {F(R.eval_error{e}) == R.eval_error{e} : R.CypherEval<A.CypherValue>},
  ih: @k: Maybe<&2, A.CypherValue> -> O.Right(glue(E.loop_push(kept, acc), k, sr), F(R.eval_ok{k}))
) -> O.Right(glue(acc, kept, F.kept(F.condition(written, sw), sp, sr)), F(E.loop_where(written, gw, _ => E.loop_keep(gp)))):
  match written sw gw:
    case False{} _ _:
      walk_item(sp, gp, hp, sr, acc, kept, F, ferr, ih)
    case True{} O.undefined{} _:
      Unit{}
    case True{} O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, gw, R.eval_ok{v}, hw) : O.Right(glue(acc, kept, F.kept(O.gives{v}, sp, sr)), F(E.loop_where(True{}, _, _ => E.loop_keep(gp))))
      kept_value(v, sp, gp, hp, sr, acc, kept, F, ferr, ih)
    case True{} O.fails{c} R.eval_error{+e}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{e}), R.eval_error{e}, ferr(e)) : O.Right(O.fails{c}, _)
      hw
    case True{} O.fails{c} R.eval_ok{w}:
      clash(O.Right(glue(acc, kept, O.fails{c}), F(E.loop_where(True{}, R.eval_ok{w}, _ => E.loop_keep(gp)))), w, c, hw)

def written_ok(m: Maybe<&2, A.CypherExpr>) -> {F.written(m) == E.is_given(m) : Bool}:
  match m:
    case None{}:
      {==}
    case Some{_}:
      {==}

# the same, the evaluator's test whether the WHERE is written (E.is_given)
def walk_where(
  +w: Maybe<&2, A.CypherExpr>,
  sw: O.Outcome,
  gw: R.CypherEval<A.CypherValue>,
  hw: O.Right(sw, gw),
  sp: O.Outcome,
  gp: R.CypherEval<A.CypherValue>,
  hp: O.Right(sp, gp),
  +sr: O.Outcome,
  +acc: List<&2, A.CypherValue>,
  +kept: Maybe<&2, A.CypherValue>,
  F: R.CypherEval<Maybe<&2, A.CypherValue>> -> R.CypherEval<A.CypherValue>,
  ferr: @e: R.CypherRuntimeError -> {F(R.eval_error{e}) == R.eval_error{e} : R.CypherEval<A.CypherValue>},
  ih: @k: Maybe<&2, A.CypherValue> -> O.Right(glue(E.loop_push(kept, acc), k, sr), F(R.eval_ok{k}))
) -> O.Right(glue(acc, kept, F.kept(F.condition(F.written(w), sw), sp, sr)), F(E.loop_where(E.is_given(w), gw, _ => E.loop_keep(gp)))):
  %written_ok(w) : O.Right(glue(acc, kept, F.kept(F.condition(F.written(w), sw), sp, sr)), F(E.loop_where(_, gw, _ => E.loop_keep(gp))))
  walk_kept(F.written(w), sw, gw, hw, sp, gp, hp, sr, acc, kept, F, ferr, ih)

# a reduce's row
def walk_reduce(
  o: O.Outcome,
  g: R.CypherEval<A.CypherValue>,
  h: O.Right(o, g),
  f: A.CypherValue -> O.Outcome,
  F: R.CypherEval<Maybe<&2, A.CypherValue>> -> R.CypherEval<A.CypherValue>,
  ferr: @e: R.CypherRuntimeError -> {F(R.eval_error{e}) == R.eval_error{e} : R.CypherEval<A.CypherValue>},
  ih: @v: A.CypherValue -> O.Right(f(v), F(R.eval_ok{Some{v}}))
) -> O.Right(O.on(o, f), F(E.loop_keep(g))):
  match o g:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : O.Right(f(v), F(E.loop_keep(_)))
      ih(v)
    case O.fails{c} R.eval_error{+e}:
      %Equal.sym(R.CypherEval<A.CypherValue>, F(R.eval_error{e}), R.eval_error{e}, ferr(e)) : O.Right(O.fails{c}, _)
      h
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(O.fails{c}, F(E.loop_keep(R.eval_ok{w}))), w, c, h)

# the rows of x IN items
def rows_ok(items: List<&2, A.CypherValue>, +x: String, +u: List<&2, R.CypherBinding>, +acc: List<&2, List<&2, R.CypherBinding>>) -> {E.item_rows_go(items, x, u, acc) == List.reverse.go(&2, List<&2, R.CypherBinding>, acc, F.rows_of(x, items, u)) : List<&2, List<&2, R.CypherBinding>>}:
  match items:
    case Nil{}:
      {==}
    case item <> rest:
      rows_ok(rest, x, u, (R.cypher_binding{x, item} <> u) <> acc)

def over_value(
  +v: A.CypherValue,
  +x: String,
  +u: List<&2, R.CypherBinding>,
  f: List<&2, List<&2, R.CypherBinding>> -> O.Outcome,
  k: List<&2, List<&2, R.CypherBinding>> -> R.CypherEval<A.CypherValue>,
  hf: @rows: List<&2, List<&2, R.CypherBinding>> -> O.Right(f(rows), k(rows))
) -> O.Right(F.over(O.gives{v}, x, u, f), E.loop_over(R.eval_ok{v}, x, u, k)):
  # gen: over_value_cases
  match v:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      %Equal.sym(List<&2, List<&2, R.CypherBinding>>, E.item_rows_go(x0, x, u, Nil{}), F.rows_of(x, x0, u), rows_ok(x0, x, u, Nil{})) : O.Right(f(F.rows_of(x, x0, u)), k(_))
      hf(F.rows_of(x, x0, u))
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

# x IN list
def over_right(
  o: O.Outcome,
  g: R.CypherEval<A.CypherValue>,
  h: O.Right(o, g),
  +x: String,
  +u: List<&2, R.CypherBinding>,
  f: List<&2, List<&2, R.CypherBinding>> -> O.Outcome,
  k: List<&2, List<&2, R.CypherBinding>> -> R.CypherEval<A.CypherValue>,
  hf: @rows: List<&2, List<&2, R.CypherBinding>> -> O.Right(f(rows), k(rows))
) -> O.Right(F.over(o, x, u, f), E.loop_over(g, x, u, k)):
  match o g:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : O.Right(F.over(O.gives{v}, x, u, f), E.loop_over(_, x, u, k))
      over_value(v, x, u, f, k, hf)
    case O.fails{c} R.eval_error{e}:
      h
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(O.fails{c}, E.loop_over(R.eval_ok{w}, x, u, k)), w, c, h)

# --- Calls and maps -------------------------------------------------------------------

def or_pick_right(c: Bool, d: Bool, +x: O.Outcome, -g: R.CypherEval<A.CypherValue>, h: O.Right(x, g)) -> O.Right(Bool.pick(O.Outcome, Bool.or(c, d), O.undefined{}, x), g):
  match c d:
    case True{} _:
      Unit{}
    case False{} True{}:
      Unit{}
    case False{} False{}:
      h

def rand_right(c: Bool, d: Bool, +x: O.Outcome, +name: String, +distinct: Bool, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, h: O.Right(x, E.apply_function(name, distinct, Nil{}, db))) -> O.Right(Bool.pick(O.Outcome, Bool.or(c, d), O.undefined{}, x), E.call_or_rand(d, u, name, distinct, Nil{}, db)):
  match c d:
    case True{} True{}:
      Unit{}
    case False{} True{}:
      Unit{}
    case True{} False{}:
      Unit{}
    case False{} False{}:
      h

# f(args), args the values
def call_value(+name: String, +distinct: Bool, args: List<&2, A.CypherValue>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> O.Right(F.v_call(String.to_lower(name), name, distinct, args, db), E.call_or_rand(E.is_rand_call(name, args), u, name, distinct, args, db)):
  match args:
    case Nil{}:
      rand_right(E.is_aggregate(String.to_lower(name)), String.eq(String.to_lower(name), "rand"), F.of_function(distinct, SF.known(String.to_lower(name)), O.told(E.apply_function(name, distinct, Nil{}, db)), Nil{}), name, distinct, db, u, PF.known_right(distinct, name, Nil{}, db))
    case +a <> +rest:
      or_pick_right(E.is_aggregate(String.to_lower(name)), String.eq(String.to_lower(name), "rand"), F.of_function(distinct, SF.known(String.to_lower(name)), O.told(E.apply_function(name, distinct, a <> rest, db)), a <> rest), E.apply_function(name, distinct, a <> rest, db), PF.known_right(distinct, name, a <> rest, db))

def values_value(+v: A.CypherValue, +name: String, +distinct: Bool, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> O.Right(F.on_list(O.gives{v}, ws => F.v_call(String.to_lower(name), name, distinct, ws, db)), E.call_values(R.eval_ok{v}, u, name, distinct, db)):
  # gen: values_value_cases
  match v:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      call_value(name, distinct, x0, db, u)
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def values_right(o: O.Outcome, g: R.CypherEval<A.CypherValue>, h: O.Right(o, g), +name: String, +distinct: Bool, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> O.Right(F.on_list(o, ws => F.v_call(String.to_lower(name), name, distinct, ws, db)), E.call_values(g, u, name, distinct, db)):
  match o g:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : O.Right(F.on_list(O.gives{v}, ws => F.v_call(String.to_lower(name), name, distinct, ws, db)), E.call_values(_, u, name, distinct, db))
      values_value(v, name, distinct, db, u)
    case O.fails{c} R.eval_error{e}:
      h
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(O.fails{c}, E.call_values(R.eval_ok{w}, u, name, distinct, db)), w, c, h)

def paths_ok(rows: List<&2, List<&2, R.CypherBinding>>) -> {E.rows_values(rows) == F.paths(rows) : List<&2, A.CypherValue>}:
  match rows:
    case Nil{}:
      {==}
    case Nil{} <> rest:
      {==}
    case (R.cypher_binding{_, path} <> _) <> rest:
      Equal.cong(List<&2, A.CypherValue>, List<&2, A.CypherValue>, ps => path <> ps, E.rows_values(rest), F.paths(rest), paths_ok(rest))

def shortest_right(r: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, all: Bool) -> O.Right(F.on_rows(r, rows => F.v_shortest(all, F.paths(rows))), E.shortest_value(r, all)):
  match r all:
    case R.eval_error{e} _:
      {==}
    case R.eval_ok{+rows} True{}:
      Equal.cong(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, ps => R.eval_ok{A.cypher_list{ps}}, E.rows_values(rows), F.paths(rows), paths_ok(rows))
    case R.eval_ok{Nil{}} False{}:
      {==}
    case R.eval_ok{Nil{} <> _} False{}:
      {==}
    case R.eval_ok{(R.cypher_binding{_, path} <> _) <> _} False{}:
      {==}

def kind_right(
  ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  kind: Maybe<&2, Bool>,
  +p: A.CypherPattern,
  +name: String,
  +distinct: Bool,
  +db: R.CypherDatabase,
  +u: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> O.Right(F.on_pattern(~ask, kind, p, name, distinct, db, u, params), E.pattern_call(~ask, kind, p, name, distinct, db, u, params)):
  match kind:
    case Some{+all}:
      shortest_right(ask(db, params, E.ask_shortest{all, p}, u), all)
    case None{}:
      on_right(
        F.v_exists(ask(db, params, E.ask_pattern{p}, u)),
        E.rows_exist(ask(db, params, E.ask_pattern{p}, u)),
        exists_right(ask(db, params, E.ask_pattern{p}, u)),
        v => F.v_call(String.to_lower(name), name, distinct, [v], db),
        value => E.apply_function(name, distinct, [value], db),
        +v => or_pick_right(E.is_aggregate(String.to_lower(name)), String.eq(String.to_lower(name), "rand"), F.of_function(distinct, SF.known(String.to_lower(name)), O.told(E.apply_function(name, distinct, [v], db)), [v]), E.apply_function(name, distinct, [v], db), PF.known_right(distinct, name, [v], db))
      )

def call_right(
  ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  pattern: Maybe<&2, A.CypherPattern>,
  +name: String,
  +distinct: Bool,
  +db: R.CypherDatabase,
  +u: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>,
  o: O.Outcome,
  g: R.CypherEval<A.CypherValue>,
  h: O.Right(o, g)
) -> O.Right(F.call_of(~ask, pattern, name, distinct, db, u, params, o), E.call_start(~ask, pattern, name, distinct, db, u, params, _ => E.call_values(g, u, name, distinct, db))):
  match pattern:
    case None{}:
      values_right(o, g, h, name, distinct, db, u)
    case Some{+p}:
      kind_right(~ask, E.shortest_kind(String.to_lower(name)), p, name, distinct, db, u, params)

def has_key_ok(+k: String, entries: List<&2, A.CypherMapEntry>) -> {R.map_has(k, entries) == F.has_key(k, entries) : Bool}:
  match entries:
    case Nil{}:
      {==}
    case A.cypher_map_entry{key, _} <> +rest:
      Equal.cong(Bool, Bool, x => Bool.pick(Bool, String.eq(k, key), True{}, x), R.map_has(k, rest), F.has_key(k, rest), has_key_ok(k, rest))

def put_ok(+k: String, +w: A.CypherValue, +later: List<&2, A.CypherMapEntry>) -> {E.map_put(A.cypher_map_entry{k, w}, later) == Bool.pick(List<&2, A.CypherMapEntry>, F.has_key(k, later), later, A.cypher_map_entry{k, w} <> later) : List<&2, A.CypherMapEntry>}:
  %has_key_ok(k, later) : {E.map_put(A.cypher_map_entry{k, w}, later) == Bool.pick(List<&2, A.CypherMapEntry>, _, later, A.cypher_map_entry{k, w} <> later) : List<&2, A.CypherMapEntry>}
  {==}

def entries_ok(items: List<&2, A.CypherMapEntryExpr>, ws: List<&2, A.CypherValue>) -> {E.map_last_wins(E.entries_of(items, ws)) == F.entries_of(items, ws) : List<&2, A.CypherMapEntry>}:
  match items ws:
    case A.cypher_map_entry_expr{+k, _} <> +rest +w <> +more:
      %Equal.sym(List<&2, A.CypherMapEntry>, E.map_last_wins(E.entries_of(rest, more)), F.entries_of(rest, more), entries_ok(rest, more)) : {E.map_put(A.cypher_map_entry{k, w}, _) == F.entries_of(A.cypher_map_entry_expr{k, A.expr_literal{A.cypher_null{}}} <> rest, w <> more) : List<&2, A.CypherMapEntry>}
      put_ok(k, w, F.entries_of(rest, more))
    case Nil{} _:
      {==}
    case _ <> _ Nil{}:
      {==}

def map_value(+items: List<&2, A.CypherMapEntryExpr>, +v: A.CypherValue) -> O.Right(F.on_list(O.gives{v}, ws => O.gives{A.cypher_map{F.entries_of(items, ws)}}), E.map_of(items, R.eval_ok{v})):
  # gen: map_value_cases
  match v:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      Equal.cong(List<&2, A.CypherMapEntry>, R.CypherEval<A.CypherValue>, es => R.eval_ok{A.cypher_map{es}}, E.map_last_wins(E.entries_of(items, x0)), F.entries_of(items, x0), entries_ok(items, x0))
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def map_right(+items: List<&2, A.CypherMapEntryExpr>, o: O.Outcome, g: R.CypherEval<A.CypherValue>, h: O.Right(o, g)) -> O.Right(F.on_list(o, ws => O.gives{A.cypher_map{F.entries_of(items, ws)}}), E.map_of(items, g)):
  match o g:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : O.Right(F.on_list(O.gives{v}, ws => O.gives{A.cypher_map{F.entries_of(items, ws)}}), E.map_of(items, _))
      map_value(items, v)
    case O.fails{c} R.eval_error{e}:
      h
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(O.fails{c}, E.map_of(items, R.eval_ok{w})), w, c, h)

# --- Quantifiers ----------------------------------------------------------------------

def some_true_ok(ts: List<&2, A.CypherValue>) -> {E.has_true(ts) == F.some_true(ts) : Bool}:
  # gen: some_true_cases
  match ts:
    case Nil{}:
      {==}
    case A.cypher_null{} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_bool{True{}} <> +rest:
      {==}
    case A.cypher_bool{False{}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_integer{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_float{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_string{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_bytes{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_date{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_time{+x0, +x1} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_local_time{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_local_datetime{+x0, +x1} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_duration{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_point{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_list{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_map{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
    case A.cypher_path{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_true(rest), F.some_true(rest), some_true_ok(rest))
  # end

def some_false_ok(ts: List<&2, A.CypherValue>) -> {E.has_false(ts) == F.some_false(ts) : Bool}:
  # gen: some_false_cases
  match ts:
    case Nil{}:
      {==}
    case A.cypher_null{} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_bool{True{}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_bool{False{}} <> +rest:
      {==}
    case A.cypher_integer{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_float{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_string{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_bytes{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_date{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_time{+x0, +x1} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_local_time{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_local_datetime{+x0, +x1} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_duration{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_point{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_list{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_map{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
    case A.cypher_path{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_false(rest), F.some_false(rest), some_false_ok(rest))
  # end

def some_null_ok(ts: List<&2, A.CypherValue>) -> {E.values_have_null(ts) == F.some_null(ts) : Bool}:
  # gen: some_null_cases
  match ts:
    case Nil{}:
      {==}
    case A.cypher_null{} <> +rest:
      {==}
    case A.cypher_bool{True{}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_bool{False{}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_integer{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_float{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_string{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_bytes{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_date{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_time{+x0, +x1} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_local_time{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_local_datetime{+x0, +x1} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_duration{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_point{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_list{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_map{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
    case A.cypher_path{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.values_have_null(rest), F.some_null(rest), some_null_ok(rest))
  # end

def two_true_ok(ts: List<&2, A.CypherValue>) -> {E.has_two_true(ts) == F.two_true(ts) : Bool}:
  # gen: two_true_cases
  match ts:
    case Nil{}:
      {==}
    case A.cypher_null{} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_bool{True{}} <> +rest:
      some_true_ok(rest)
    case A.cypher_bool{False{}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_integer{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_float{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_string{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_bytes{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_date{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_time{+x0, +x1} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_local_time{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_local_datetime{+x0, +x1} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_duration{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_point{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_list{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_map{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
    case A.cypher_path{+x0} <> +rest:
      Equal.cong(Bool, Bool, b => b, E.has_two_true(rest), F.two_true(rest), two_true_ok(rest))
  # end

def quantifier_ok(kind: A.CypherQuantifierKind, +ts: List<&2, A.CypherValue>) -> {E.quantified(R.eval_ok{A.cypher_list{ts}}, kind) == R.eval_ok{F.v_quantifier(kind, ts)} : R.CypherEval<A.CypherValue>}:
  match kind:
    case A.quantifier_all{}:
      %some_false_ok(ts) : {E.quantified(R.eval_ok{A.cypher_list{ts}}, A.quantifier_all{}) == R.eval_ok{F.decide(_, False{}, F.some_null(ts), True{})} : R.CypherEval<A.CypherValue>}
      %some_null_ok(ts) : {E.quantified(R.eval_ok{A.cypher_list{ts}}, A.quantifier_all{}) == R.eval_ok{F.decide(E.has_false(ts), False{}, _, True{})} : R.CypherEval<A.CypherValue>}
      {==}
    case A.quantifier_any{}:
      %some_true_ok(ts) : {E.quantified(R.eval_ok{A.cypher_list{ts}}, A.quantifier_any{}) == R.eval_ok{F.decide(_, True{}, F.some_null(ts), False{})} : R.CypherEval<A.CypherValue>}
      %some_null_ok(ts) : {E.quantified(R.eval_ok{A.cypher_list{ts}}, A.quantifier_any{}) == R.eval_ok{F.decide(E.has_true(ts), True{}, _, False{})} : R.CypherEval<A.CypherValue>}
      {==}
    case A.quantifier_none{}:
      %some_true_ok(ts) : {E.quantified(R.eval_ok{A.cypher_list{ts}}, A.quantifier_none{}) == R.eval_ok{F.decide(_, False{}, F.some_null(ts), True{})} : R.CypherEval<A.CypherValue>}
      %some_null_ok(ts) : {E.quantified(R.eval_ok{A.cypher_list{ts}}, A.quantifier_none{}) == R.eval_ok{F.decide(E.has_true(ts), False{}, _, True{})} : R.CypherEval<A.CypherValue>}
      {==}
    case A.quantifier_single{}:
      %two_true_ok(ts) : {E.quantified(R.eval_ok{A.cypher_list{ts}}, A.quantifier_single{}) == R.eval_ok{F.decide(_, False{}, F.some_null(ts), F.some_true(ts))} : R.CypherEval<A.CypherValue>}
      %some_null_ok(ts) : {E.quantified(R.eval_ok{A.cypher_list{ts}}, A.quantifier_single{}) == R.eval_ok{F.decide(E.has_two_true(ts), False{}, _, F.some_true(ts))} : R.CypherEval<A.CypherValue>}
      %some_true_ok(ts) : {E.quantified(R.eval_ok{A.cypher_list{ts}}, A.quantifier_single{}) == R.eval_ok{F.decide(E.has_two_true(ts), False{}, E.values_have_null(ts), _)} : R.CypherEval<A.CypherValue>}
      {==}

def quantified_value(+kind: A.CypherQuantifierKind, +v: A.CypherValue) -> O.Right(F.on_list(O.gives{v}, ts => O.gives{F.v_quantifier(kind, ts)}), E.quantified(R.eval_ok{v}, kind)):
  # gen: quantified_value_cases
  match v:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      quantifier_ok(kind, x0)
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def quantified_right(+kind: A.CypherQuantifierKind, o: O.Outcome, g: R.CypherEval<A.CypherValue>, h: O.Right(o, g)) -> O.Right(F.on_list(o, ts => O.gives{F.v_quantifier(kind, ts)}), E.quantified(g, kind)):
  match o g:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : O.Right(F.on_list(O.gives{v}, ts => O.gives{F.v_quantifier(kind, ts)}), E.quantified(_, kind))
      quantified_value(kind, v)
    case O.fails{c} R.eval_error{e}:
      h
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(O.fails{c}, E.quantified(R.eval_ok{w}, kind)), w, c, h)

# --- CASE -----------------------------------------------------------------------------

def branch_right(+c: A.CypherValue, st: O.Outcome, gt: R.CypherEval<A.CypherValue>, ht: O.Right(st, gt), sr: O.Outcome, gr: R.CypherEval<A.CypherValue>, hr: O.Right(sr, gr)) -> O.Right(F.branch(c, st, sr), R.eval_bind(Bool, A.CypherValue, E.case_matches(E.eval_expr{}, c), matches => E.case_next(matches, _ => gt, _ => gr))):
  # gen: branch_cases
  match c:
    case A.cypher_null{}:
      hr
    case A.cypher_bool{True{}}:
      ht
    case A.cypher_bool{False{}}:
      hr
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}
  # end

def truth_branch(t: FQ.Truth, st: O.Outcome, gt: R.CypherEval<A.CypherValue>, ht: O.Right(st, gt), sr: O.Outcome, gr: R.CypherEval<A.CypherValue>, hr: O.Right(sr, gr)) -> O.Right(O.on(FQ.answer(Some{t}), c => F.branch(c, st, sr)), E.case_next(E.ternary_is_true(PQ.ternary(t)), _ => gt, _ => gr)):
  match t:
    case FQ.yes{}:
      ht
    case FQ.no{}:
      hr
    case FQ.unknown{}:
      hr

def equal_branch(m: Maybe<&2, FQ.Truth>, +x: Maybe<&2, Bool>, h: PQ.Agree(m, x), st: O.Outcome, gt: R.CypherEval<A.CypherValue>, ht: O.Right(st, gt), sr: O.Outcome, gr: R.CypherEval<A.CypherValue>, hr: O.Right(sr, gr)) -> O.Right(O.on(FQ.answer(m), c => F.branch(c, st, sr)), E.case_next(E.ternary_is_true(x), _ => gt, _ => gr)):
  match m:
    case None{}:
      Unit{}
    case Some{t}:
      %Equal.sym(Maybe<&2, Bool>, x, PQ.ternary(t), h) : O.Right(O.on(FQ.answer(Some{t}), c => F.branch(c, st, sr)), E.case_next(E.ternary_is_true(_), _ => gt, _ => gr))
      truth_branch(t, st, gt, ht, sr, gr, hr)

def eq_branch(+v: A.CypherValue, +w: A.CypherValue, st: O.Outcome, gt: R.CypherEval<A.CypherValue>, ht: O.Right(st, gt), sr: O.Outcome, gr: R.CypherEval<A.CypherValue>, hr: O.Right(sr, gr)) -> O.Right(O.on(FQ.v_eq(v, w), c => F.branch(c, st, sr)), R.eval_bind(Bool, A.CypherValue, E.case_matches(E.eval_case{v}, w), matches => E.case_next(matches, _ => gt, _ => gr))):
  equal_branch(FQ.eq3(v, w), E.ternary_eq(v, w), PQ.eq3_ok(v, w), st, gt, ht, sr, gr, hr)

# --- The expression recursion ------------------------------------------------------

# a walk's rest, after an error: the error
def list_err(~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, rest: List<&2, A.CypherExpr>, +acc: List<&2, A.CypherValue>, +e: R.CypherRuntimeError, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>) -> {E.eval_go(~ask, Some{A.expr_list{rest}}, 0n, Nil{}, E.eval_loop{acc, R.eval_error{e}}, db, u, params) == R.eval_error{e} : R.CypherEval<A.CypherValue>}:
  match rest:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def call_err(~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, +name: String, rest: List<&2, A.CypherExpr>, +distinct: Bool, +acc: List<&2, A.CypherValue>, +e: R.CypherRuntimeError, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>) -> {E.eval_go(~ask, Some{A.expr_function{name, rest, distinct}}, 0n, Nil{}, E.eval_loop{acc, R.eval_error{e}}, db, u, params) == R.eval_error{e} : R.CypherEval<A.CypherValue>}:
  match rest:
    case Nil{}:
      {==}
    case _ <> _:
      {==}

def map_err(~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, rest: List<&2, A.CypherMapEntryExpr>, +acc: List<&2, A.CypherValue>, +e: R.CypherRuntimeError, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>) -> {E.eval_go(~ask, Some{A.expr_map{rest}}, 0n, Nil{}, E.eval_loop{acc, R.eval_error{e}}, db, u, params) == R.eval_error{e} : R.CypherEval<A.CypherValue>}:
  match rest:
    case Nil{}:
      {==}
    case A.cypher_map_entry_expr{_, _} <> _:
      {==}

def RowsErr(~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, m: A.CypherExpr, +rows: List<&2, List<&2, R.CypherBinding>>, +acc: List<&2, A.CypherValue>, +e: R.CypherRuntimeError, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>) -> Type:
  match m:
    case A.expr_list_comprehension{+x, +list, +where_expr, +projection}:
      {E.eval_go(~ask, Some{A.expr_list_comprehension{x, list, where_expr, projection}}, 0n, rows, E.eval_loop{acc, R.eval_error{e}}, db, u, params) == R.eval_error{e} : R.CypherEval<A.CypherValue>}
    case A.expr_pattern_comprehension{+x, +pattern, +where_expr, +projection}:
      {E.eval_go(~ask, Some{A.expr_pattern_comprehension{x, pattern, where_expr, projection}}, 0n, rows, E.eval_loop{acc, R.eval_error{e}}, db, u, params) == R.eval_error{e} : R.CypherEval<A.CypherValue>}
    case A.expr_quantifier{+kind, +x, +list, +where_expr}:
      {E.eval_go(~ask, Some{A.expr_quantifier{kind, x, list, where_expr}}, 0n, rows, E.eval_loop{acc, R.eval_error{e}}, db, u, params) == R.eval_error{e} : R.CypherEval<A.CypherValue>}
    case A.expr_reduce{+a, +init, +x, +list, +body}:
      {E.eval_go(~ask, Some{A.expr_reduce{a, init, x, list, body}}, 0n, rows, E.eval_loop{acc, R.eval_error{e}}, db, u, params) == R.eval_error{e} : R.CypherEval<A.CypherValue>}
    case _:
      Unit

def rows_err(~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, +m: A.CypherExpr, rows: List<&2, List<&2, R.CypherBinding>>, +acc: List<&2, A.CypherValue>, +e: R.CypherRuntimeError, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>) -> RowsErr(~ask, m, rows, acc, e, db, u, params):
  # gen: rows_err_cases
  match m rows:
    case A.expr_list_comprehension{_, _, _, _} Nil{}:
      {==}
    case A.expr_list_comprehension{_, _, _, _} _ <> _:
      {==}
    case A.expr_pattern_comprehension{_, _, _, _} Nil{}:
      {==}
    case A.expr_pattern_comprehension{_, _, _, _} _ <> _:
      {==}
    case A.expr_quantifier{_, _, _, _} Nil{}:
      {==}
    case A.expr_quantifier{_, _, _, _} _ <> _:
      {==}
    case A.expr_reduce{_, _, _, _, _} Nil{}:
      {==}
    case A.expr_reduce{_, _, _, _, _} _ <> _:
      {==}
    case A.expr_literal{_} _:
      Unit{}
    case A.expr_variable{_} _:
      Unit{}
    case A.expr_parameter{_} _:
      Unit{}
    case A.expr_property{_, _} _:
      Unit{}
    case A.expr_label_test{_, _} _:
      Unit{}
    case A.expr_index{_, _} _:
      Unit{}
    case A.expr_slice{_, _, _, _} _:
      Unit{}
    case A.expr_unary{_, _} _:
      Unit{}
    case A.expr_binary{_, _, _} _:
      Unit{}
    case A.expr_function{_, _, _} _:
      Unit{}
    case A.expr_case{_, _, _} _:
      Unit{}
    case A.expr_list{_} _:
      Unit{}
    case A.expr_map{_} _:
      Unit{}
    case A.expr_pattern{_} _:
      Unit{}
    case A.expr_count_star{} _:
      Unit{}
    case A.expr_star{} _:
      Unit{}
    case A.expr_all{} _:
      Unit{}
    case A.expr_exists{_} _:
      Unit{}
    case A.expr_exists_subquery{_} _:
      Unit{}
    case A.expr_count_subquery{_} _:
      Unit{}
  # end

# The claims of the recursion: what the evaluator answers, by its mode
def Loop(
  ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  m: Maybe<&2, A.CypherExpr>,
  last: R.CypherEval<Maybe<&2, A.CypherValue>>,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +so_far: A.CypherValue,
  +acc: List<&2, A.CypherValue>,
  +db: R.CypherDatabase,
  +u: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> Type:
  # gen: loop_claim
  match m last:
    case None{} _:
      Unit
    case Some{A.expr_list{+items}} R.eval_ok{+kept}:
      O.Right(glue(acc, kept, F.meaning_of(~ask, Some{A.expr_list{items}}, 0n, rows, so_far, db, u, params)), E.eval_go(~ask, Some{A.expr_list{items}}, 0n, rows, E.eval_loop{acc, R.eval_ok{kept}}, db, u, params))
    case Some{A.expr_list{items}} R.eval_error{_}:
      Unit
    case Some{A.expr_map{+items}} R.eval_ok{+kept}:
      O.Right(glue(acc, kept, F.meaning_of(~ask, Some{A.expr_map{items}}, 0n, rows, so_far, db, u, params)), E.eval_go(~ask, Some{A.expr_map{items}}, 0n, rows, E.eval_loop{acc, R.eval_ok{kept}}, db, u, params))
    case Some{A.expr_map{items}} R.eval_error{_}:
      Unit
    case Some{A.expr_function{+name, +args, +distinct}} R.eval_ok{+kept}:
      O.Right(glue(acc, kept, F.meaning_of(~ask, Some{A.expr_function{name, args, distinct}}, 0n, rows, so_far, db, u, params)), E.eval_go(~ask, Some{A.expr_function{name, args, distinct}}, 0n, rows, E.eval_loop{acc, R.eval_ok{kept}}, db, u, params))
    case Some{A.expr_function{name, args, distinct}} R.eval_error{_}:
      Unit
    case Some{A.expr_list_comprehension{+x, +list, +where_expr, +projection}} R.eval_ok{+kept}:
      O.Right(glue(acc, kept, F.meaning_of(~ask, Some{A.expr_list_comprehension{x, list, where_expr, projection}}, 0n, rows, so_far, db, u, params)), E.eval_go(~ask, Some{A.expr_list_comprehension{x, list, where_expr, projection}}, 0n, rows, E.eval_loop{acc, R.eval_ok{kept}}, db, u, params))
    case Some{A.expr_list_comprehension{x, list, where_expr, projection}} R.eval_error{_}:
      Unit
    case Some{A.expr_pattern_comprehension{+x, +pattern, +where_expr, +projection}} R.eval_ok{+kept}:
      O.Right(glue(acc, kept, F.meaning_of(~ask, Some{A.expr_pattern_comprehension{x, pattern, where_expr, projection}}, 0n, rows, so_far, db, u, params)), E.eval_go(~ask, Some{A.expr_pattern_comprehension{x, pattern, where_expr, projection}}, 0n, rows, E.eval_loop{acc, R.eval_ok{kept}}, db, u, params))
    case Some{A.expr_pattern_comprehension{x, pattern, where_expr, projection}} R.eval_error{_}:
      Unit
    case Some{A.expr_quantifier{+kind, +x, +list, +where_expr}} R.eval_ok{+kept}:
      O.Right(glue(acc, kept, F.meaning_of(~ask, Some{A.expr_quantifier{kind, x, list, where_expr}}, 0n, rows, so_far, db, u, params)), E.eval_go(~ask, Some{A.expr_quantifier{kind, x, list, where_expr}}, 0n, rows, E.eval_loop{acc, R.eval_ok{kept}}, db, u, params))
    case Some{A.expr_quantifier{kind, x, list, where_expr}} R.eval_error{_}:
      Unit
    case Some{A.expr_reduce{+a, +init, +x, +list, +e}} R.eval_ok{Some{+v}}:
      O.Right(F.meaning_of(~ask, Some{A.expr_reduce{a, init, x, list, e}}, 0n, rows, v, db, u, params), E.eval_go(~ask, Some{A.expr_reduce{a, init, x, list, e}}, 0n, rows, E.eval_loop{acc, R.eval_ok{Some{v}}}, db, u, params))
    case Some{A.expr_reduce{_, _, _, _, _}} R.eval_ok{None{}}:
      Unit
    case Some{A.expr_reduce{_, _, _, _, _}} R.eval_error{_}:
      Unit
    case Some{A.expr_literal{_}} _:
      Unit
    case Some{A.expr_variable{_}} _:
      Unit
    case Some{A.expr_parameter{_}} _:
      Unit
    case Some{A.expr_property{_, _}} _:
      Unit
    case Some{A.expr_label_test{_, _}} _:
      Unit
    case Some{A.expr_index{_, _}} _:
      Unit
    case Some{A.expr_slice{_, _, _, _}} _:
      Unit
    case Some{A.expr_unary{_, _}} _:
      Unit
    case Some{A.expr_binary{_, _, _}} _:
      Unit
    case Some{A.expr_case{_, _, _}} _:
      Unit
    case Some{A.expr_pattern{_}} _:
      Unit
    case Some{A.expr_count_star{}} _:
      Unit
    case Some{A.expr_star{}} _:
      Unit
    case Some{A.expr_all{}} _:
      Unit
    case Some{A.expr_exists{_}} _:
      Unit
    case Some{A.expr_exists_subquery{_}} _:
      Unit
    case Some{A.expr_count_subquery{_}} _:
      Unit
  # end

def CaseClaim(
  ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  m: Maybe<&2, A.CypherExpr>,
  +v: A.CypherValue,
  +db: R.CypherDatabase,
  +u: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> Type:
  match m:
    case Some{A.expr_case{Some{+i}, +branches, +fallback}}:
      {F.meaning_of(~ask, Some{i}, 1n, Nil{}, A.cypher_null{}, db, u, params) == O.gives{v} : O.Outcome} -> O.Right(F.meaning_of(~ask, Some{A.expr_case{Some{i}, branches, fallback}}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_case{Some{i}, branches, fallback}}, 0n, Nil{}, E.eval_case{v}, db, u, params))
    case _:
      Unit

def Claim(
  ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  +m: Maybe<&2, A.CypherExpr>,
  part: Nat,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +so_far: A.CypherValue,
  mode: E.CypherEvalMode,
  +db: R.CypherDatabase,
  +u: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> Type:
  match part mode:
    case 1n E.eval_expr{}:
      O.Right(F.meaning_of(~ask, m, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, m, 1n, Nil{}, E.eval_expr{}, db, u, params))
    case 0n E.eval_loop{acc, last}:
      Loop(~ask, m, last, rows, so_far, acc, db, u, params)
    case 0n E.eval_case{v}:
      CaseClaim(~ask, m, v, db, u, params)
    case _ _:
      Unit

# the value of a CASE's input, in a CASE's claim
# f of a value, k of the evaluator's, knowing which value it is
def on_right_eq(
  o: O.Outcome,
  g: R.CypherEval<A.CypherValue>,
  h: O.Right(o, g),
  f: A.CypherValue -> O.Outcome,
  k: A.CypherValue -> R.CypherEval<A.CypherValue>,
  hf: @v: A.CypherValue -> {o == O.gives{v} : O.Outcome} -> O.Right(f(v), k(v))
) -> O.Right(O.on(o, f), R.eval_bind(A.CypherValue, A.CypherValue, g, k)):
  match o g:
    case O.undefined{} _:
      Unit{}
    case O.gives{+v} _:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : O.Right(f(v), R.eval_bind(A.CypherValue, A.CypherValue, _, k))
      hf(v, {==})
    case O.fails{c} R.eval_error{e}:
      h
    case O.fails{c} R.eval_ok{w}:
      clash(O.Right(O.fails{c}, k(w)), w, c, h)

def case_in(+o: O.Outcome, +v: A.CypherValue, +hv: {o == O.gives{v} : O.Outcome}, f: A.CypherValue -> O.Outcome, g: R.CypherEval<A.CypherValue>, h: O.Right(O.on(o, f), g)) -> O.Right(f(v), g):
  %hv : O.Right(O.on(_, f), g)
  h

def pattern_ok(args: List<&2, A.CypherExpr>) -> {E.pattern_argument(args) == F.pattern_in(args) : Maybe<&2, A.CypherPattern>}:
  # gen: pattern_ok_cases
  match args:
    case Nil{}:
      {==}
    case _ <> _ <> _:
      {==}
    case [A.expr_literal{_}]:
      {==}
    case [A.expr_variable{_}]:
      {==}
    case [A.expr_parameter{_}]:
      {==}
    case [A.expr_property{_, _}]:
      {==}
    case [A.expr_label_test{_, _}]:
      {==}
    case [A.expr_index{_, _}]:
      {==}
    case [A.expr_slice{_, _, _, _}]:
      {==}
    case [A.expr_unary{_, _}]:
      {==}
    case [A.expr_binary{_, _, _}]:
      {==}
    case [A.expr_function{_, _, _}]:
      {==}
    case [A.expr_case{_, _, _}]:
      {==}
    case [A.expr_list{_}]:
      {==}
    case [A.expr_map{_}]:
      {==}
    case [A.expr_list_comprehension{_, _, _, _}]:
      {==}
    case [A.expr_pattern{_}]:
      {==}
    case [A.expr_count_star{}]:
      {==}
    case [A.expr_star{}]:
      {==}
    case [A.expr_all{}]:
      {==}
    case [A.expr_quantifier{_, _, _, _}]:
      {==}
    case [A.expr_exists{_}]:
      {==}
    case [A.expr_exists_subquery{_}]:
      {==}
    case [A.expr_count_subquery{_}]:
      {==}
    case [A.expr_pattern_comprehension{_, _, _, _}]:
      {==}
    case [A.expr_reduce{_, _, _, _, _}]:
      {==}
  # end

def right_go(
  ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  m: Maybe<&2, A.CypherExpr>,
  +part: Nat,
  +rows: List<&2, List<&2, R.CypherBinding>>,
  +so_far: A.CypherValue,
  +mode: E.CypherEvalMode,
  +db: R.CypherDatabase,
  +u: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> Claim(~ask, m, part, rows, so_far, mode, db, u, params):
  # gen: main_cases
  match m part rows mode:
    case None{} 0n _ E.eval_expr{}:
      Unit{}
    case None{} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case None{} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case None{} 0n _ E.eval_case{v}:
      Unit{}
    case None{} 1n _ E.eval_expr{}:
      {==}
    case None{} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case None{} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case None{} 1n _ E.eval_case{v}:
      Unit{}
    case None{} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case None{} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case None{} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case None{} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_literal{+value}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_literal{+value}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_literal{+value}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_literal{+value}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_literal{+value}} 1n _ E.eval_expr{}:
      {==}
    case Some{A.expr_literal{+value}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_literal{+value}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_literal{+value}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_literal{+value}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_literal{+value}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_literal{+value}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_literal{+value}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_variable{+name}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_variable{+name}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_variable{+name}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_variable{+name}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_variable{+name}} 1n _ E.eval_expr{}:
      variable_right(name, u)
    case Some{A.expr_variable{+name}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_variable{+name}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_variable{+name}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_variable{+name}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_variable{+name}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_variable{+name}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_variable{+name}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_parameter{+name}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_parameter{+name}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_parameter{+name}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_parameter{+name}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_parameter{+name}} 1n _ E.eval_expr{}:
      parameter_right(name, params)
    case Some{A.expr_parameter{+name}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_parameter{+name}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_parameter{+name}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_parameter{+name}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_parameter{+name}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_parameter{+name}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_parameter{+name}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{base}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +v => F.v_key(v, k), +value => E.property_value(value, k), +v => key_right(v, k))
    case Some{A.expr_property{+base, +k}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_property{+base, +k}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{base}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +v => F.v_label(v, label), +value => E.apply_label_test(value, label), +v => label_right(v, label))
    case Some{A.expr_label_test{+base, +label}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_label_test{+base, +label}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{base}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +v => O.on(F.meaning_of(~ask, Some{index}, 1n, Nil{}, A.cypher_null{}, db, u, params), +i => F.v_element(v, i)), +base_value => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{index}, 1n, Nil{}, E.eval_expr{}, db, u, params), +index_value => E.apply_index(index_value, base_value)), +v => on_right(F.meaning_of(~ask, Some{index}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{index}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{index}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +i => F.v_element(v, i), +index_value => E.apply_index(index_value, v), +i => element_right(v, i)))
    case Some{A.expr_index{+base, +index}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_index{+base, +index}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 1n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, +start, +stop, Some{+step}}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{base}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +v => F.on_bound(F.written(None{}), F.meaning_of(~ask, None{}, 1n, Nil{}, A.cypher_null{}, db, u, params), +i => F.on_bound(F.written(None{}), F.meaning_of(~ask, None{}, 1n, Nil{}, A.cypher_null{}, db, u, params), +j => FI.v_slice(v, i, j))), +b => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +s => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(b, s, t, p)))), +v => bound_right(False{}, F.meaning_of(~ask, None{}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, None{}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +i => F.on_bound(F.written(None{}), F.meaning_of(~ask, None{}, 1n, Nil{}, A.cypher_null{}, db, u, params), +j => FI.v_slice(v, i, j)), +s => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(v, s, t, p))), +i => bound_right(False{}, F.meaning_of(~ask, None{}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, None{}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +j => FI.v_slice(v, i, j), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(v, PI.bound_of(i), t, p)), +j => PI.slice_right(v, i, j))))
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, None{}, None{}}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{base}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +v => F.on_bound(F.written(None{}), F.meaning_of(~ask, None{}, 1n, Nil{}, A.cypher_null{}, db, u, params), +i => F.on_bound(F.written(Some{stop}), F.meaning_of(~ask, Some{stop}, 1n, Nil{}, A.cypher_null{}, db, u, params), +j => FI.v_slice(v, i, j))), +b => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +s => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(Some{stop}), E.eval_go(~ask, Some{stop}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(b, s, t, p)))), +v => bound_right(False{}, F.meaning_of(~ask, None{}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, None{}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +i => F.on_bound(F.written(Some{stop}), F.meaning_of(~ask, Some{stop}, 1n, Nil{}, A.cypher_null{}, db, u, params), +j => FI.v_slice(v, i, j)), +s => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(Some{stop}), E.eval_go(~ask, Some{stop}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(v, s, t, p))), +i => bound_right(True{}, F.meaning_of(~ask, Some{stop}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{stop}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{stop}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +j => FI.v_slice(v, i, j), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(v, PI.bound_of(i), t, p)), +j => PI.slice_right(v, i, j))))
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, None{}, Some{+stop}, None{}}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{base}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +v => F.on_bound(F.written(Some{start}), F.meaning_of(~ask, Some{start}, 1n, Nil{}, A.cypher_null{}, db, u, params), +i => F.on_bound(F.written(None{}), F.meaning_of(~ask, None{}, 1n, Nil{}, A.cypher_null{}, db, u, params), +j => FI.v_slice(v, i, j))), +b => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(Some{start}), E.eval_go(~ask, Some{start}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +s => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(b, s, t, p)))), +v => bound_right(True{}, F.meaning_of(~ask, Some{start}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{start}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{start}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +i => F.on_bound(F.written(None{}), F.meaning_of(~ask, None{}, 1n, Nil{}, A.cypher_null{}, db, u, params), +j => FI.v_slice(v, i, j)), +s => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(v, s, t, p))), +i => bound_right(False{}, F.meaning_of(~ask, None{}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, None{}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +j => FI.v_slice(v, i, j), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(v, PI.bound_of(i), t, p)), +j => PI.slice_right(v, i, j))))
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, None{}, None{}}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{base}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +v => F.on_bound(F.written(Some{start}), F.meaning_of(~ask, Some{start}, 1n, Nil{}, A.cypher_null{}, db, u, params), +i => F.on_bound(F.written(Some{stop}), F.meaning_of(~ask, Some{stop}, 1n, Nil{}, A.cypher_null{}, db, u, params), +j => FI.v_slice(v, i, j))), +b => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(Some{start}), E.eval_go(~ask, Some{start}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +s => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(Some{stop}), E.eval_go(~ask, Some{stop}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(b, s, t, p)))), +v => bound_right(True{}, F.meaning_of(~ask, Some{start}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{start}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{start}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +i => F.on_bound(F.written(Some{stop}), F.meaning_of(~ask, Some{stop}, 1n, Nil{}, A.cypher_null{}, db, u, params), +j => FI.v_slice(v, i, j)), +s => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(Some{stop}), E.eval_go(~ask, Some{stop}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(v, s, t, p))), +i => bound_right(True{}, F.meaning_of(~ask, Some{stop}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{stop}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{stop}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +j => FI.v_slice(v, i, j), +t => R.eval_bind(E.CypherSliceBound, A.CypherValue, E.slice_bound_given(E.is_given(None{}), E.eval_go(~ask, None{}, 1n, Nil{}, E.eval_expr{}, db, u, params)), +p => E.finish_slice_bound(v, PI.bound_of(i), t, p)), +j => PI.slice_right(v, i, j))))
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_slice{+base, Some{+start}, Some{+stop}, None{}}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{arg}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{arg}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{arg}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +v => F.v_unary(op, v), +value => E.apply_unary(op, value), +v => unary_right(op, v))
    case Some{A.expr_unary{+op, +arg}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_unary{+op, +arg}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 1n _ E.eval_expr{}:
      or_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params))
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_or{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_xor{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_xor{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => F.v_xor(a, y), +rv => E.apply_binary(A.binary_xor{}, a, rv), +y => xor_right(a, y)))
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_xor{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 1n _ E.eval_expr{}:
      and_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params))
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_and{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_eq{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_eq{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FQ.v_eq(a, y), +rv => E.apply_binary(A.binary_eq{}, a, rv), +y => PQ.eq_right(a, y)))
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_eq{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_neq{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_neq{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FQ.v_neq(a, y), +rv => E.apply_binary(A.binary_neq{}, a, rv), +y => PQ.neq_right(a, y)))
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_neq{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_lt{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_lt{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FO.v_lt(a, y), +rv => E.apply_binary(A.binary_lt{}, a, rv), +y => PO.lt_right(a, y)))
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_lt{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_le{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_le{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FO.v_le(a, y), +rv => E.apply_binary(A.binary_le{}, a, rv), +y => PO.le_right(a, y)))
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_le{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_gt{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_gt{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FO.v_gt(a, y), +rv => E.apply_binary(A.binary_gt{}, a, rv), +y => PO.gt_right(a, y)))
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_gt{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_ge{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_ge{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FO.v_ge(a, y), +rv => E.apply_binary(A.binary_ge{}, a, rv), +y => PO.ge_right(a, y)))
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ge{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_in{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_in{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FQ.v_in(a, y), +rv => E.apply_binary(A.binary_in{}, a, rv), +y => PQ.in_right(y, a)))
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_in{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_starts_with{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_starts_with{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FS.v_starts_with(a, y), +rv => E.apply_binary(A.binary_starts_with{}, a, rv), +y => PS.starts_with_right(a, y)))
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_starts_with{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_ends_with{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_ends_with{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FS.v_ends_with(a, y), +rv => E.apply_binary(A.binary_ends_with{}, a, rv), +y => PS.ends_with_right(a, y)))
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_ends_with{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_contains{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_contains{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FS.v_contains(a, y), +rv => E.apply_binary(A.binary_contains{}, a, rv), +y => PS.contains_right(a, y)))
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_contains{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_add{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_add{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FA.v_add(a, y), +rv => E.apply_binary(A.binary_add{}, a, rv), +y => PA.add_right(a, y)))
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_add{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_sub{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_sub{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FA.v_sub(a, y), +rv => E.apply_binary(A.binary_sub{}, a, rv), +y => PA.sub_right(a, y)))
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_sub{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_mul{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_mul{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FA.v_mul(a, y), +rv => E.apply_binary(A.binary_mul{}, a, rv), +y => PA.mul_right(a, y)))
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mul{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_div{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_div{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FA.v_div(a, y), +rv => E.apply_binary(A.binary_div{}, a, rv), +y => PA.div_right(a, y)))
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_div{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_mod{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_mod{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FA.v_mod(a, y), +rv => E.apply_binary(A.binary_mod{}, a, rv), +y => PA.mod_right(a, y)))
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_mod{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_pow{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +lv => R.eval_bind(A.CypherValue, A.CypherValue, E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), +rv => E.apply_binary(A.binary_pow{}, lv, rv)), +a => on_right(F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{right}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +y => FA.v_pow(a, y), +rv => E.apply_binary(A.binary_pow{}, a, rv), +y => PA.pow_right(a, y)))
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_pow{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_is_null{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +value => R.eval_ok{A.cypher_bool{E.is_null(value)}}, +a => is_null_right(a))
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_null{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{left}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +a => F.v_binary(A.binary_is_not_null{}, a, F.meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +value => R.eval_ok{A.cypher_bool{Bool.not(E.is_null(value))}}, +a => is_not_null_right(a))
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_binary{A.binary_is_not_null{}, +left, +right}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_list{Nil{}}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_list{Nil{}}} 0n _ E.eval_loop{+acc, R.eval_ok{+kept}}:
      {==}
    case Some{A.expr_list{Nil{}}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_list{Nil{}}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_list{Nil{}}} 1n _ E.eval_expr{}:
      glue_nil(F.meaning_of(~ask, Some{A.expr_list{Nil{}}}, 0n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_list{Nil{}}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), right_go(~ask, Some{A.expr_list{Nil{}}}, 0n, Nil{}, A.cypher_null{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params))
    case Some{A.expr_list{Nil{}}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_list{Nil{}}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_list{Nil{}}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_list{Nil{}}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_list{Nil{}}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_list{Nil{}}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_list{Nil{}}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_list{+item <> +rest}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_list{+item <> +rest}} 0n _ E.eval_loop{+acc, R.eval_ok{+kept}}:
      walk_item(F.meaning_of(~ask, Some{item}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{item}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{item}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), F.meaning_of(~ask, Some{A.expr_list{rest}}, 0n, Nil{}, A.cypher_null{}, db, u, params), acc, kept, +l => E.eval_go(~ask, Some{A.expr_list{rest}}, 0n, Nil{}, E.eval_loop{E.loop_push(kept, acc), l}, db, u, params), +e => list_err(~ask, rest, E.loop_push(kept, acc), e, db, u, params), +k => right_go(~ask, Some{A.expr_list{rest}}, 0n, Nil{}, A.cypher_null{}, E.eval_loop{E.loop_push(kept, acc), R.eval_ok{k}}, db, u, params))
    case Some{A.expr_list{+item <> +rest}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_list{+item <> +rest}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_list{+item <> +rest}} 1n _ E.eval_expr{}:
      glue_nil(F.meaning_of(~ask, Some{A.expr_list{item <> rest}}, 0n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_list{item <> rest}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), right_go(~ask, Some{A.expr_list{item <> rest}}, 0n, Nil{}, A.cypher_null{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params))
    case Some{A.expr_list{+item <> +rest}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_list{+item <> +rest}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_list{+item <> +rest}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_list{+item <> +rest}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_list{+item <> +rest}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_list{+item <> +rest}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_list{+item <> +rest}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_map{Nil{}}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_map{Nil{}}} 0n _ E.eval_loop{+acc, R.eval_ok{+kept}}:
      {==}
    case Some{A.expr_map{Nil{}}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_map{Nil{}}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_map{Nil{}}} 1n _ E.eval_expr{}:
      map_right(Nil{}, F.meaning_of(~ask, Some{A.expr_map{Nil{}}}, 0n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_map{Nil{}}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), glue_nil(F.meaning_of(~ask, Some{A.expr_map{Nil{}}}, 0n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_map{Nil{}}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), right_go(~ask, Some{A.expr_map{Nil{}}}, 0n, Nil{}, A.cypher_null{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params)))
    case Some{A.expr_map{Nil{}}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_map{Nil{}}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_map{Nil{}}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_map{Nil{}}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_map{Nil{}}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_map{Nil{}}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_map{Nil{}}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 0n _ E.eval_loop{+acc, R.eval_ok{+kept}}:
      walk_item(F.meaning_of(~ask, Some{value}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{value}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{value}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), F.meaning_of(~ask, Some{A.expr_map{rest}}, 0n, Nil{}, A.cypher_null{}, db, u, params), acc, kept, +l => E.eval_go(~ask, Some{A.expr_map{rest}}, 0n, Nil{}, E.eval_loop{E.loop_push(kept, acc), l}, db, u, params), +e => map_err(~ask, rest, E.loop_push(kept, acc), e, db, u, params), +k => right_go(~ask, Some{A.expr_map{rest}}, 0n, Nil{}, A.cypher_null{}, E.eval_loop{E.loop_push(kept, acc), R.eval_ok{k}}, db, u, params))
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 1n _ E.eval_expr{}:
      map_right(A.cypher_map_entry_expr{key, value} <> rest, F.meaning_of(~ask, Some{A.expr_map{A.cypher_map_entry_expr{key, value} <> rest}}, 0n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_map{A.cypher_map_entry_expr{key, value} <> rest}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), glue_nil(F.meaning_of(~ask, Some{A.expr_map{A.cypher_map_entry_expr{key, value} <> rest}}, 0n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_map{A.cypher_map_entry_expr{key, value} <> rest}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), right_go(~ask, Some{A.expr_map{A.cypher_map_entry_expr{key, value} <> rest}}, 0n, Nil{}, A.cypher_null{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params)))
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_map{A.cypher_map_entry_expr{+key, +value} <> +rest}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 0n _ E.eval_loop{+acc, R.eval_ok{+kept}}:
      {==}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 1n _ E.eval_expr{}:
      %pattern_ok(Nil{}) : O.Right(F.call_of(~ask, _, name, distinct, db, u, params, F.meaning_of(~ask, Some{A.expr_function{name, Nil{}, distinct}}, 0n, Nil{}, A.cypher_null{}, db, u, params)), E.call_start(~ask, E.pattern_argument(Nil{}), name, distinct, db, u, params, _ => E.call_values(E.eval_go(~ask, Some{A.expr_function{name, Nil{}, distinct}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), u, name, distinct, db)))
      call_right(~ask, E.pattern_argument(Nil{}), name, distinct, db, u, params, F.meaning_of(~ask, Some{A.expr_function{name, Nil{}, distinct}}, 0n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_function{name, Nil{}, distinct}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), glue_nil(F.meaning_of(~ask, Some{A.expr_function{name, Nil{}, distinct}}, 0n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_function{name, Nil{}, distinct}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), right_go(~ask, Some{A.expr_function{name, Nil{}, distinct}}, 0n, Nil{}, A.cypher_null{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params)))
    case Some{A.expr_function{+name, Nil{}, +distinct}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_function{+name, Nil{}, +distinct}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 0n _ E.eval_loop{+acc, R.eval_ok{+kept}}:
      walk_item(F.meaning_of(~ask, Some{arg}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{arg}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{arg}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), F.meaning_of(~ask, Some{A.expr_function{name, rest, distinct}}, 0n, Nil{}, A.cypher_null{}, db, u, params), acc, kept, +l => E.eval_go(~ask, Some{A.expr_function{name, rest, distinct}}, 0n, Nil{}, E.eval_loop{E.loop_push(kept, acc), l}, db, u, params), +e => call_err(~ask, name, rest, distinct, E.loop_push(kept, acc), e, db, u, params), +k => right_go(~ask, Some{A.expr_function{name, rest, distinct}}, 0n, Nil{}, A.cypher_null{}, E.eval_loop{E.loop_push(kept, acc), R.eval_ok{k}}, db, u, params))
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 1n _ E.eval_expr{}:
      %pattern_ok(arg <> rest) : O.Right(F.call_of(~ask, _, name, distinct, db, u, params, F.meaning_of(~ask, Some{A.expr_function{name, arg <> rest, distinct}}, 0n, Nil{}, A.cypher_null{}, db, u, params)), E.call_start(~ask, E.pattern_argument(arg <> rest), name, distinct, db, u, params, _ => E.call_values(E.eval_go(~ask, Some{A.expr_function{name, arg <> rest, distinct}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), u, name, distinct, db)))
      call_right(~ask, E.pattern_argument(arg <> rest), name, distinct, db, u, params, F.meaning_of(~ask, Some{A.expr_function{name, arg <> rest, distinct}}, 0n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_function{name, arg <> rest, distinct}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), glue_nil(F.meaning_of(~ask, Some{A.expr_function{name, arg <> rest, distinct}}, 0n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_function{name, arg <> rest, distinct}}, 0n, Nil{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), right_go(~ask, Some{A.expr_function{name, arg <> rest, distinct}}, 0n, Nil{}, A.cypher_null{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params)))
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_function{+name, +arg <> +rest, +distinct}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 0n Nil{} E.eval_loop{+acc, R.eval_ok{+kept}}:
      {==}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 0n +row <> +rest E.eval_loop{+acc, R.eval_ok{+kept}}:
      walk_where(where_expr, F.meaning_of(~ask, where_expr, 1n, Nil{}, A.cypher_null{}, db, row, params), E.eval_go(~ask, where_expr, 1n, Nil{}, E.eval_expr{}, db, row, params), right_go(~ask, where_expr, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, row, params), F.meaning_of(~ask, Some{projection}, 1n, Nil{}, A.cypher_null{}, db, row, params), E.eval_go(~ask, Some{projection}, 1n, Nil{}, E.eval_expr{}, db, row, params), right_go(~ask, Some{projection}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, row, params), F.meaning_of(~ask, Some{A.expr_list_comprehension{variable, list, where_expr, projection}}, 0n, rest, A.cypher_null{}, db, u, params), acc, kept, +l => E.eval_go(~ask, Some{A.expr_list_comprehension{variable, list, where_expr, projection}}, 0n, rest, E.eval_loop{E.loop_push(kept, acc), l}, db, u, params), +e => rows_err(~ask, A.expr_list_comprehension{variable, list, where_expr, projection}, rest, E.loop_push(kept, acc), e, db, u, params), +k => right_go(~ask, Some{A.expr_list_comprehension{variable, list, where_expr, projection}}, 0n, rest, A.cypher_null{}, E.eval_loop{E.loop_push(kept, acc), R.eval_ok{k}}, db, u, params))
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 1n _ E.eval_expr{}:
      over_right(F.meaning_of(~ask, Some{list}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{list}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{list}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), variable, u, +each => F.meaning_of(~ask, Some{A.expr_list_comprehension{variable, list, where_expr, projection}}, 0n, each, A.cypher_null{}, db, u, params), +item_rows => E.eval_go(~ask, Some{A.expr_list_comprehension{variable, list, where_expr, projection}}, 0n, item_rows, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), +rows => glue_nil(F.meaning_of(~ask, Some{A.expr_list_comprehension{variable, list, where_expr, projection}}, 0n, rows, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_list_comprehension{variable, list, where_expr, projection}}, 0n, rows, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), right_go(~ask, Some{A.expr_list_comprehension{variable, list, where_expr, projection}}, 0n, rows, A.cypher_null{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params)))
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_list_comprehension{+variable, +list, +where_expr, +projection}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 0n Nil{} E.eval_loop{+acc, R.eval_ok{+kept}}:
      {==}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 0n +row <> +rest E.eval_loop{+acc, R.eval_ok{+kept}}:
      walk_where(where_expr, F.meaning_of(~ask, where_expr, 1n, Nil{}, A.cypher_null{}, db, row, params), E.eval_go(~ask, where_expr, 1n, Nil{}, E.eval_expr{}, db, row, params), right_go(~ask, where_expr, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, row, params), F.meaning_of(~ask, Some{projection}, 1n, Nil{}, A.cypher_null{}, db, row, params), E.eval_go(~ask, Some{projection}, 1n, Nil{}, E.eval_expr{}, db, row, params), right_go(~ask, Some{projection}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, row, params), F.meaning_of(~ask, Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}, 0n, rest, A.cypher_null{}, db, u, params), acc, kept, +l => E.eval_go(~ask, Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}, 0n, rest, E.eval_loop{E.loop_push(kept, acc), l}, db, u, params), +e => rows_err(~ask, A.expr_pattern_comprehension{variable, pattern, where_expr, projection}, rest, E.loop_push(kept, acc), e, db, u, params), +k => right_go(~ask, Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}, 0n, rest, A.cypher_null{}, E.eval_loop{E.loop_push(kept, acc), R.eval_ok{k}}, db, u, params))
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 1n _ E.eval_expr{}:
      rows_right(ask(db, params, E.ask_pattern{pattern}, u), +each => F.meaning_of(~ask, Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}, 0n, each, A.cypher_null{}, db, u, params), +matches => E.eval_go(~ask, Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}, 0n, matches, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), +rows => glue_nil(F.meaning_of(~ask, Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}, 0n, rows, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}, 0n, rows, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), right_go(~ask, Some{A.expr_pattern_comprehension{variable, pattern, where_expr, projection}}, 0n, rows, A.cypher_null{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params)))
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 0n Nil{} E.eval_loop{+acc, R.eval_ok{+kept}}:
      {==}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 0n row <> +rest E.eval_loop{+acc, R.eval_ok{+kept}}:
      walk_truth(F.meaning_of(~ask, Some{where_expr}, 1n, Nil{}, A.cypher_null{}, db, row, params), E.eval_go(~ask, Some{where_expr}, 1n, Nil{}, E.eval_expr{}, db, row, params), right_go(~ask, Some{where_expr}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, row, params), F.meaning_of(~ask, Some{A.expr_quantifier{kind, variable, list, where_expr}}, 0n, rest, A.cypher_null{}, db, u, params), acc, kept, +l => E.eval_go(~ask, Some{A.expr_quantifier{kind, variable, list, where_expr}}, 0n, rest, E.eval_loop{E.loop_push(kept, acc), l}, db, u, params), +e => rows_err(~ask, A.expr_quantifier{kind, variable, list, where_expr}, rest, E.loop_push(kept, acc), e, db, u, params), +k => right_go(~ask, Some{A.expr_quantifier{kind, variable, list, where_expr}}, 0n, rest, A.cypher_null{}, E.eval_loop{E.loop_push(kept, acc), R.eval_ok{k}}, db, u, params))
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 1n _ E.eval_expr{}:
      over_right(F.meaning_of(~ask, Some{list}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{list}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{list}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), variable, u, +each => F.on_list(F.meaning_of(~ask, Some{A.expr_quantifier{kind, variable, list, where_expr}}, 0n, each, A.cypher_null{}, db, u, params), +ts => O.gives{F.v_quantifier(kind, ts)}), +item_rows => E.quantified(E.eval_go(~ask, Some{A.expr_quantifier{kind, variable, list, where_expr}}, 0n, item_rows, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), kind), +rows => quantified_right(kind, F.meaning_of(~ask, Some{A.expr_quantifier{kind, variable, list, where_expr}}, 0n, rows, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_quantifier{kind, variable, list, where_expr}}, 0n, rows, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), glue_nil(F.meaning_of(~ask, Some{A.expr_quantifier{kind, variable, list, where_expr}}, 0n, rows, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_quantifier{kind, variable, list, where_expr}}, 0n, rows, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params), right_go(~ask, Some{A.expr_quantifier{kind, variable, list, where_expr}}, 0n, rows, A.cypher_null{}, E.eval_loop{Nil{}, R.eval_ok{None{}}}, db, u, params))))
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_quantifier{+kind, +variable, +list, +where_expr}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 0n Nil{} E.eval_loop{+acc, R.eval_ok{Some{+v}}}:
      {==}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 0n row <> +rest E.eval_loop{+acc, R.eval_ok{Some{+v}}}:
      walk_reduce(F.meaning_of(~ask, Some{expression}, 1n, Nil{}, A.cypher_null{}, db, R.cypher_binding{accumulator, v} <> row, params), E.eval_go(~ask, Some{expression}, 1n, Nil{}, E.eval_expr{}, db, R.cypher_binding{accumulator, v} <> row, params), right_go(~ask, Some{expression}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, R.cypher_binding{accumulator, v} <> row, params), +next => F.meaning_of(~ask, Some{A.expr_reduce{accumulator, init, variable, list, expression}}, 0n, rest, next, db, u, params), +l => E.eval_go(~ask, Some{A.expr_reduce{accumulator, init, variable, list, expression}}, 0n, rest, E.eval_loop{acc, l}, db, u, params), +e => rows_err(~ask, A.expr_reduce{accumulator, init, variable, list, expression}, rest, acc, e, db, u, params), +n => right_go(~ask, Some{A.expr_reduce{accumulator, init, variable, list, expression}}, 0n, rest, n, E.eval_loop{acc, R.eval_ok{Some{n}}}, db, u, params))
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 0n _ E.eval_loop{_, R.eval_ok{None{}}}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{init}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{init}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{init}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +start => F.over(F.meaning_of(~ask, Some{list}, 1n, Nil{}, A.cypher_null{}, db, u, params), variable, u, +each => F.meaning_of(~ask, Some{A.expr_reduce{accumulator, init, variable, list, expression}}, 0n, each, start, db, u, params)), +value => E.loop_over(E.eval_go(~ask, Some{list}, 1n, Nil{}, E.eval_expr{}, db, u, params), variable, u, +item_rows => E.eval_go(~ask, Some{A.expr_reduce{accumulator, init, variable, list, expression}}, 0n, item_rows, E.eval_loop{Nil{}, R.eval_ok{Some{value}}}, db, u, params)), +start => over_right(F.meaning_of(~ask, Some{list}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{list}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{list}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), variable, u, +each => F.meaning_of(~ask, Some{A.expr_reduce{accumulator, init, variable, list, expression}}, 0n, each, start, db, u, params), +item_rows => E.eval_go(~ask, Some{A.expr_reduce{accumulator, init, variable, list, expression}}, 0n, item_rows, E.eval_loop{Nil{}, R.eval_ok{Some{start}}}, db, u, params), +rows => right_go(~ask, Some{A.expr_reduce{accumulator, init, variable, list, expression}}, 0n, rows, start, E.eval_loop{Nil{}, R.eval_ok{Some{start}}}, db, u, params)))
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_reduce{+accumulator, +init, +variable, +list, +expression}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 1n _ E.eval_expr{}:
      right_go(~ask, fallback, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params)
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{None{}, Nil{}, +fallback}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{when}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{when}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{when}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +c => F.branch(c, F.meaning_of(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, db, u, params), F.meaning_of(~ask, Some{A.expr_case{None{}, rest, fallback}}, 1n, Nil{}, A.cypher_null{}, db, u, params)), +when_value => R.eval_bind(Bool, A.CypherValue, E.case_matches(E.eval_expr{}, when_value), +matches => E.case_next(matches, _ => E.eval_go(~ask, Some{then}, 1n, Nil{}, E.eval_expr{}, db, u, params), _ => E.eval_go(~ask, Some{A.expr_case{None{}, rest, fallback}}, 1n, Nil{}, E.eval_expr{}, db, u, params))), +c => branch_right(c, F.meaning_of(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{then}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), F.meaning_of(~ask, Some{A.expr_case{None{}, rest, fallback}}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_case{None{}, rest, fallback}}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{A.expr_case{None{}, rest, fallback}}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params)))
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, +when, +then} <> +rest, +fallback}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 0n _ E.eval_case{+v}:
      +hv => %Equal.sym(O.Outcome, F.meaning_of(~ask, Some{input}, 1n, Nil{}, A.cypher_null{}, db, u, params), O.gives{v}, hv) : O.Right(O.on(_, _ => F.meaning_of(~ask, fallback, 1n, Nil{}, A.cypher_null{}, db, u, params)), E.eval_go(~ask, fallback, 1n, Nil{}, E.eval_expr{}, db, u, params))
      right_go(~ask, fallback, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params)
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 1n _ E.eval_expr{}:
      on_right(F.meaning_of(~ask, Some{input}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{input}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{input}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), _ => F.meaning_of(~ask, fallback, 1n, Nil{}, A.cypher_null{}, db, u, params), +value => E.eval_go(~ask, Some{A.expr_case{Some{input}, Nil{}, fallback}}, 0n, Nil{}, E.eval_case{value}, db, u, params), +v => right_go(~ask, fallback, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params))
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, Nil{}, +fallback}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 0n _ E.eval_case{+v}:
      +hv => %Equal.sym(O.Outcome, F.meaning_of(~ask, Some{input}, 1n, Nil{}, A.cypher_null{}, db, u, params), O.gives{v}, hv) : O.Right(O.on(_, +x => O.on(F.meaning_of(~ask, Some{when}, 1n, Nil{}, A.cypher_null{}, db, u, params), +w => O.on(FQ.v_eq(x, w), +c => F.branch(c, F.meaning_of(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, db, u, params), F.meaning_of(~ask, Some{A.expr_case{Some{input}, rest, fallback}}, 1n, Nil{}, A.cypher_null{}, db, u, params))))), E.eval_go(~ask, Some{A.expr_case{Some{input}, A.cypher_case_branch{copy, when, then} <> rest, fallback}}, 0n, Nil{}, E.eval_case{v}, db, u, params))
      on_right(F.meaning_of(~ask, Some{when}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{when}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{when}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +w => O.on(FQ.v_eq(v, w), +c => F.branch(c, F.meaning_of(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, db, u, params), F.meaning_of(~ask, Some{A.expr_case{Some{input}, rest, fallback}}, 1n, Nil{}, A.cypher_null{}, db, u, params))), +when_value => R.eval_bind(Bool, A.CypherValue, E.case_matches(E.eval_case{v}, when_value), +matches => E.case_next(matches, _ => E.eval_go(~ask, Some{then}, 1n, Nil{}, E.eval_expr{}, db, u, params), _ => E.eval_go(~ask, Some{A.expr_case{Some{input}, rest, fallback}}, 0n, Nil{}, E.eval_case{v}, db, u, params))), +w => eq_branch(v, w, F.meaning_of(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{then}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), F.meaning_of(~ask, Some{A.expr_case{Some{input}, rest, fallback}}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{A.expr_case{Some{input}, rest, fallback}}, 0n, Nil{}, E.eval_case{v}, db, u, params), right_go(~ask, Some{A.expr_case{Some{input}, rest, fallback}}, 0n, Nil{}, A.cypher_null{}, E.eval_case{v}, db, u, params)(hv)))
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 1n _ E.eval_expr{}:
      on_right_eq(F.meaning_of(~ask, Some{input}, 1n, Nil{}, A.cypher_null{}, db, u, params), E.eval_go(~ask, Some{input}, 1n, Nil{}, E.eval_expr{}, db, u, params), right_go(~ask, Some{input}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params), +v => O.on(F.meaning_of(~ask, Some{when}, 1n, Nil{}, A.cypher_null{}, db, u, params), +w => O.on(FQ.v_eq(v, w), +c => F.branch(c, F.meaning_of(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, db, u, params), F.meaning_of(~ask, Some{A.expr_case{Some{input}, rest, fallback}}, 1n, Nil{}, A.cypher_null{}, db, u, params)))), +value => E.eval_go(~ask, Some{A.expr_case{Some{input}, A.cypher_case_branch{copy, when, then} <> rest, fallback}}, 0n, Nil{}, E.eval_case{value}, db, u, params), +v => +hv => case_in(F.meaning_of(~ask, Some{input}, 1n, Nil{}, A.cypher_null{}, db, u, params), v, hv, +x => O.on(F.meaning_of(~ask, Some{when}, 1n, Nil{}, A.cypher_null{}, db, u, params), +w => O.on(FQ.v_eq(x, w), +c => F.branch(c, F.meaning_of(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, db, u, params), F.meaning_of(~ask, Some{A.expr_case{Some{input}, rest, fallback}}, 1n, Nil{}, A.cypher_null{}, db, u, params)))), E.eval_go(~ask, Some{A.expr_case{Some{input}, A.cypher_case_branch{copy, when, then} <> rest, fallback}}, 0n, Nil{}, E.eval_case{v}, db, u, params), right_go(~ask, Some{A.expr_case{Some{input}, A.cypher_case_branch{copy, when, then} <> rest, fallback}}, 0n, Nil{}, A.cypher_null{}, E.eval_case{v}, db, u, params)(hv)))
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{+copy, +when, +then} <> +rest, +fallback}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 1n _ E.eval_expr{}:
      exists_right(ask(db, params, E.ask_pattern{pattern}, u))
    case Some{A.expr_pattern{+pattern}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_pattern{+pattern}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 1n _ E.eval_expr{}:
      exists_right(ask(db, params, E.ask_pattern{pattern}, u))
    case Some{A.expr_exists{+pattern}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_exists{+pattern}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 1n _ E.eval_expr{}:
      exists_right(ask(db, params, E.ask_exists{tokens}, u))
    case Some{A.expr_exists_subquery{+tokens}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_exists_subquery{+tokens}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 1n _ E.eval_expr{}:
      count_right(ask(db, params, E.ask_count{tokens}, u))
    case Some{A.expr_count_subquery{+tokens}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_count_subquery{+tokens}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_count_star{}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_count_star{}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_count_star{}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_count_star{}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_count_star{}} 1n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_count_star{}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_count_star{}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_count_star{}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_count_star{}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_count_star{}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_count_star{}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_count_star{}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_star{}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_star{}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_star{}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_star{}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_star{}} 1n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_star{}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_star{}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_star{}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_star{}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_star{}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_star{}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_star{}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_all{}} 0n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_all{}} 0n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_all{}} 0n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_all{}} 0n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_all{}} 1n _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_all{}} 1n _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_all{}} 1n _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_all{}} 1n _ E.eval_case{v}:
      Unit{}
    case Some{A.expr_all{}} 1n+1n+_ _ E.eval_expr{}:
      Unit{}
    case Some{A.expr_all{}} 1n+1n+_ _ E.eval_loop{acc, R.eval_ok{kept}}:
      Unit{}
    case Some{A.expr_all{}} 1n+1n+_ _ E.eval_loop{_, R.eval_error{_}}:
      Unit{}
    case Some{A.expr_all{}} 1n+1n+_ _ E.eval_case{v}:
      Unit{}
  # end

# --- The laws -------------------------------------------------------------------------

def L.right(ask, e, db, u, params):
  right_go(~ask, Some{e}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params)

def L.right_with(hook, e, db, u, params):
  right_go(~(+d => +p => a => +r => PX.ask_rows(d, p, a, r, q => hook(d, p, q, r))), Some{e}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params)

def L.right_plain(e, db, u, params):
  right_go(~E.no_rows, Some{e}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params)

def here(e: A.CypherExpr, db: R.CypherDatabase, u: List<&2, R.CypherBinding>, params: List<&2, R.CypherBinding>) -> O.Right(F.meaning_here(e, db, u, params), PX.eval_expression(e, db, u, params)):
  right_go(~(+d => +p => a => +r => PX.ask_rows(d, p, a, r, q => PX.no_subquery_hook(d, p, q, r))), Some{e}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, params)

def MaybeDisc(P: Type, m: Maybe<&2, A.CypherValue>) -> Type:
  match m:
    case Some{_}:
      P
    case None{}:
      Unit

def none_some(P: Type, -v: A.CypherValue, e: {None{} == Some{v} : Maybe<&2, A.CypherValue>}) -> P:
  %e : MaybeDisc(P, _)
  Unit{}

def or_default(m: Maybe<&2, A.CypherValue>, d: A.CypherValue) -> A.CypherValue:
  match m:
    case Some{x}:
      x
    case None{}:
      d

# a value of the semantics is the evaluator's
def sound_of(o: O.Outcome, +g: R.CypherEval<A.CypherValue>, h: O.Right(o, g), +v: A.CypherValue, e: {O.value_of(o) == Some{v} : Maybe<&2, A.CypherValue>}) -> {g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}:
  match o:
    case O.gives{+w}:
      %Equal.cong(Maybe<&2, A.CypherValue>, A.CypherValue, m => or_default(m, w), Some{w}, Some{v}, e) : {g == R.eval_ok{_} : R.CypherEval<A.CypherValue>}
      h
    case O.fails{c}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case O.undefined{}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)

def value_sound_proof(+e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, v: A.CypherValue, h: {F.value(e, db, u, params) == Some{v} : Maybe<&2, A.CypherValue>}) -> {PX.eval_expression(e, db, u, params) == R.eval_ok{v} : R.CypherEval<A.CypherValue>}:
  sound_of(F.meaning_here(e, db, u, params), PX.eval_expression(e, db, u, params), here(e, db, u, params), v, h)

def truth_value_of(+w: A.CypherValue, +g: R.CypherEval<A.CypherValue>, h: {g == R.eval_ok{w} : R.CypherEval<A.CypherValue>}, +v: A.CypherValue, e: {O.value_of(F.a_truth(w)) == Some{v} : Maybe<&2, A.CypherValue>}) -> {g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}:
  # gen: truth_value_of_cases
  match w:
    case A.cypher_null{}:
      %Equal.cong(Maybe<&2, A.CypherValue>, A.CypherValue, m => or_default(m, A.cypher_null{}), Some{A.cypher_null{}}, Some{v}, e) : {g == R.eval_ok{_} : R.CypherEval<A.CypherValue>}
      h
    case A.cypher_bool{+x0}:
      %Equal.cong(Maybe<&2, A.CypherValue>, A.CypherValue, m => or_default(m, A.cypher_bool{x0}), Some{A.cypher_bool{x0}}, Some{v}, e) : {g == R.eval_ok{_} : R.CypherEval<A.CypherValue>}
      h
    case A.cypher_integer{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_float{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_string{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_bytes{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_date{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_time{+x0, +x1}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_local_time{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_local_datetime{+x0, +x1}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_duration{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_point{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_list{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_map{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case A.cypher_path{+x0}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
  # end

# a truth value of the semantics is the evaluator's value
def truth_of(o: O.Outcome, +g: R.CypherEval<A.CypherValue>, h: O.Right(o, g), +v: A.CypherValue, e: {O.value_of(O.on(o, F.a_truth)) == Some{v} : Maybe<&2, A.CypherValue>}) -> {g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}:
  match o:
    case O.gives{+w}:
      truth_value_of(w, g, h, v, e)
    case O.fails{c}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)
    case O.undefined{}:
      none_some({g == R.eval_ok{v} : R.CypherEval<A.CypherValue>}, v, e)

def truth_sound_proof(+e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, v: A.CypherValue, h: {F.truth(e, db, u, params) == Some{v} : Maybe<&2, A.CypherValue>}) -> {PX.eval_expression(e, db, u, params) == R.eval_ok{v} : R.CypherEval<A.CypherValue>}:
  truth_of(F.meaning_here(e, db, u, params), PX.eval_expression(e, db, u, params), here(e, db, u, params), v, h)

def BoolDisc(P: Type, b: Bool) -> Type:
  match b:
    case True{}:
      P
    case False{}:
      Unit

# an answer, where the semantics gives one, is it
def complete_of(o: O.Outcome, +g: R.CypherEval<A.CypherValue>, h: O.Right(o, g), d: {O.is_defined(o) == True{} : Bool}) -> {O.told(g) == o : O.Outcome}:
  match o:
    case O.gives{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, g, R.eval_ok{v}, h) : {O.told(_) == O.gives{v} : O.Outcome}
      {==}
    case O.fails{c}:
      h
    case O.undefined{}:
      %d : BoolDisc({O.told(g) == O.undefined{} : O.Outcome}, _)
      Unit{}

def complete_proof(+e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, h: {O.is_defined(F.meaning_here(e, db, u, params)) == True{} : Bool}) -> {O.told(PX.eval_expression(e, db, u, params)) == F.meaning_here(e, db, u, params) : O.Outcome}:
  complete_of(F.meaning_here(e, db, u, params), PX.eval_expression(e, db, u, params), here(e, db, u, params), h)

def L.value_sound(e, db, u, params, v, h):
  value_sound_proof(e, db, u, params, v, h)

def L.truth_sound(e, db, u, params, v, h):
  truth_sound_proof(e, db, u, params, v, h)

def L.complete(e, db, u, params, h):
  complete_proof(e, db, u, params, h)
