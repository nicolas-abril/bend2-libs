# The functions SpecFunctions.bend defines: the evaluator's answer to f(args) is
# the one it gives (known_right). The evaluator finds a function by its name in
# lower case; FormalNames.bend turns "String.eq says it is that name" into "it
# is that name". (The case analyses between "gen" and "end" lines are
# tools/formal_gen.py's.)
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Word64.bend as W
import ./Integer.bend as I
import ./Float64.bend as FL
import ./Temporal.bend as T
import ./ExprEval.bend as E
import ./Outcome.bend as O
import ./SpecFunctions.bend as SF
import ./Formal.bend as F
import ./FormalNames.bend as N

def told_right(x: R.CypherEval<A.CypherValue>) -> O.Right(O.told(x), x):
  match x:
    case R.eval_ok{v}:
      {==}
    case R.eval_error{e}:
      {==}

# --- lists and paths ---------------------------------------------------------------

def count_ok(ws: List<&2, A.CypherValue>) -> {R.runtime_list_length(A.CypherValue, ws) == SF.count(ws) : U32}:
  match ws:
    case Nil{}:
      {==}
    case _ <> rest:
      Equal.cong(U32, U32, n => U32.add(1, n), R.runtime_list_length(A.CypherValue, rest), SF.count(rest), count_ok(rest))

def last_ok(ws: List<&2, A.CypherValue>) -> {E.value_or_null(R.runtime_list_last(A.CypherValue, ws)) == SF.final(ws) : A.CypherValue}:
  match ws:
    case Nil{}:
      {==}
    case _ <> Nil{}:
      {==}
    case _ <> +v <> +rest:
      last_ok(v <> rest)

def keys_ok(entries: List<&2, A.CypherMapEntry>) -> {R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(entries)) == SF.key_strings(entries) : List<&2, A.CypherValue>}:
  match entries:
    case Nil{}:
      {==}
    case A.cypher_map_entry{k, _} <> +rest:
      Equal.cong(List<&2, A.CypherValue>, List<&2, A.CypherValue>, xs => A.cypher_string{k} <> xs, R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(rest)), SF.key_strings(rest), keys_ok(rest))

def strings_ok(xs: List<&2, String>) -> {R.runtime_list_map(String, A.CypherValue, label => A.cypher_string{label}, xs) == SF.strings(xs) : List<&2, A.CypherValue>}:
  match xs:
    case Nil{}:
      {==}
    case x <> +rest:
      Equal.cong(List<&2, A.CypherValue>, List<&2, A.CypherValue>, ys => A.cypher_string{x} <> ys, R.runtime_list_map(String, A.CypherValue, label => A.cypher_string{label}, rest), SF.strings(rest), strings_ok(rest))

def nodes_ok(ws: List<&2, A.CypherValue>) -> {R.path_nodes(ws) == SF.path_nodes(ws) : List<&2, A.CypherValue>}:
  # gen: nodes_ok_cases
  match ws:
    case Nil{}:
      {==}
    case A.cypher_null{} <> +rest:
      nodes_ok(rest)
    case A.cypher_bool{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_integer{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_float{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_string{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_bytes{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_date{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_time{+x0, +x1} <> +rest:
      nodes_ok(rest)
    case A.cypher_local_time{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_local_datetime{+x0, +x1} <> +rest:
      nodes_ok(rest)
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> +rest:
      nodes_ok(rest)
    case A.cypher_duration{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_point{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_list{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_map{+x0} <> +rest:
      nodes_ok(rest)
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> +rest:
      Equal.cong(List<&2, A.CypherValue>, List<&2, A.CypherValue>, l => A.cypher_node{A.cypher_node_value{x0, x1, x2}} <> l, R.path_nodes(rest), SF.path_nodes(rest), nodes_ok(rest))
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> +rest:
      nodes_ok(rest)
    case A.cypher_path{+x0} <> +rest:
      nodes_ok(rest)
  # end

def rels_ok(ws: List<&2, A.CypherValue>) -> {R.path_relationships(ws) == SF.path_relationships(ws) : List<&2, A.CypherValue>}:
  # gen: rels_ok_cases
  match ws:
    case Nil{}:
      {==}
    case A.cypher_null{} <> +rest:
      rels_ok(rest)
    case A.cypher_bool{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_integer{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_float{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_string{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_bytes{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_date{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_time{+x0, +x1} <> +rest:
      rels_ok(rest)
    case A.cypher_local_time{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_local_datetime{+x0, +x1} <> +rest:
      rels_ok(rest)
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> +rest:
      rels_ok(rest)
    case A.cypher_duration{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_point{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_list{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_map{+x0} <> +rest:
      rels_ok(rest)
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> +rest:
      rels_ok(rest)
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> +rest:
      Equal.cong(List<&2, A.CypherValue>, List<&2, A.CypherValue>, l => A.cypher_relationship{A.cypher_relationship_value{x0, x1, x2, x3, x4}} <> l, R.path_relationships(rest), SF.path_relationships(rest), rels_ok(rest))
    case A.cypher_path{+x0} <> +rest:
      rels_ok(rest)
  # end

def coalesce_ok(args: List<&2, A.CypherValue>) -> {E.coalesce_values(args) == R.eval_ok{SF.first_value(args)} : R.CypherEval<A.CypherValue>}:
  # gen: coalesce_ok_cases
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> +rest:
      coalesce_ok(rest)
    case A.cypher_bool{+x0} <> +rest:
      {==}
    case A.cypher_integer{+x0} <> +rest:
      {==}
    case A.cypher_float{+x0} <> +rest:
      {==}
    case A.cypher_string{+x0} <> +rest:
      {==}
    case A.cypher_bytes{+x0} <> +rest:
      {==}
    case A.cypher_date{+x0} <> +rest:
      {==}
    case A.cypher_time{+x0, +x1} <> +rest:
      {==}
    case A.cypher_local_time{+x0} <> +rest:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> +rest:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> +rest:
      {==}
    case A.cypher_duration{+x0} <> +rest:
      {==}
    case A.cypher_point{+x0} <> +rest:
      {==}
    case A.cypher_list{+x0} <> +rest:
      {==}
    case A.cypher_map{+x0} <> +rest:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> +rest:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> +rest:
      {==}
    case A.cypher_path{+x0} <> +rest:
      {==}
  # end

def length_ok(+ws: List<&2, A.CypherValue>) -> {R.runtime_list_length(A.CypherValue, R.path_relationships(ws)) == SF.count(SF.path_relationships(ws)) : U32}:
  %rels_ok(ws) : {R.runtime_list_length(A.CypherValue, R.path_relationships(ws)) == SF.count(_) : U32}
  count_ok(R.path_relationships(ws))

# a deleted entity's
def alive_right(c: Bool, +x: List<&2, A.CypherValue>, +y: List<&2, A.CypherValue>, h: {x == y : List<&2, A.CypherValue>}) -> O.Right(Bool.pick(O.Outcome, c, O.fails{"EntityNotFound"}, O.gives{A.cypher_list{y}}), Bool.pick(R.CypherEval<A.CypherValue>, c, E.deleted_entity_access(), R.eval_ok{A.cypher_list{x}})):
  match c:
    case True{}:
      {==}
    case False{}:
      Equal.cong(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, l => R.eval_ok{A.cypher_list{l}}, x, y, h)

# --- numbers and text -------------------------------------------------------------

def negated_ok(m: Maybe<&2, W.W64>) -> O.Right(SF.negated(m), E.checked_wide(I.of_w64(m))):
  match m:
    case None{}:
      {==}
    case Some{x}:
      {==}

def abs_int(c: Bool, +n: W.W64) -> O.Right(Bool.pick(O.Outcome, c, SF.negated(W.i64_sub_checked(W.W64{0, 0}, n)), O.gives{A.cypher_integer{n}}), Bool.pick(R.CypherEval<A.CypherValue>, c, E.checked_wide(I.of_w64(W.i64_sub_checked(W.W64{0, 0}, n))), R.eval_ok{A.cypher_integer{n}})):
  match c:
    case True{}:
      negated_ok(W.i64_sub_checked(W.W64{0, 0}, n))
    case False{}:
      {==}

def sign_int(c: Cmp) -> O.Right(O.gives{SF.sign_of(c)}, Bool.pick(R.CypherEval<A.CypherValue>, Cmp.is_lt(c), R.eval_ok{A.neg_int(1)}, Bool.pick(R.CypherEval<A.CypherValue>, Cmp.is_gt(c), R.eval_ok{A.int(1)}, R.eval_ok{A.int(0)}))):
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def sign_float(c: Bool, d: Bool) -> O.Right(O.gives{Bool.pick(A.CypherValue, c, SF.sign_of(LT{}), Bool.pick(A.CypherValue, d, SF.sign_of(GT{}), SF.sign_of(EQ{})))}, Bool.pick(R.CypherEval<A.CypherValue>, c, R.eval_ok{A.neg_int(1)}, Bool.pick(R.CypherEval<A.CypherValue>, d, R.eval_ok{A.int(1)}, R.eval_ok{A.int(0)}))):
  match c d:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def text_truth_ok(c: Bool, d: Bool) -> O.Right(O.gives{Bool.pick(A.CypherValue, c, A.cypher_bool{True{}}, Bool.pick(A.CypherValue, d, A.cypher_bool{False{}}, A.cypher_null{}))}, Bool.pick(R.CypherEval<A.CypherValue>, c, R.eval_ok{A.cypher_bool{True{}}}, Bool.pick(R.CypherEval<A.CypherValue>, d, R.eval_ok{A.cypher_bool{False{}}}, R.eval_ok{A.cypher_null{}}))):
  match c d:
    case True{} _:
      {==}
    case False{} True{}:
      {==}
    case False{} False{}:
      {==}

def shown_ok(m: Maybe<&2, String>) -> O.Right(SF.shown(m), E.maybe_fold(String, R.CypherEval<A.CypherValue>, m, R.eval_error{R.runtime_type_error{"scalar value", "x"}}, text => R.eval_ok{A.cypher_string{text}})):
  match m:
    case None{}:
      Unit{}
    case Some{t}:
      {==}

# --- each function --------------------------------------------------------------------
# gen: function_cases
def f_size_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_size{}, a), E.apply_function_at("size", name, False{}, [a], db)):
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
      Equal.cong(U32, R.CypherEval<A.CypherValue>, n => R.eval_ok{A.int(n)}, R.runtime_list_length(A.CypherValue, x0), SF.count(x0), count_ok(x0))
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}

def f_size_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_size{}, args), E.apply_function_at("size", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_size_one(name, a, db)

def f_head_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_head{}, a), E.apply_function_at("head", name, False{}, [a], db)):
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
    case A.cypher_list{Nil{}}:
      {==}
    case A.cypher_list{+x0 <> +x1}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}

def f_head_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_head{}, args), E.apply_function_at("head", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_head_one(name, a, db)

def f_last_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_last{}, a), E.apply_function_at("last", name, False{}, [a], db)):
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
      Equal.cong(A.CypherValue, R.CypherEval<A.CypherValue>, v => R.eval_ok{v}, E.value_or_null(R.runtime_list_last(A.CypherValue, x0)), SF.final(x0), last_ok(x0))
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}

def f_last_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_last{}, args), E.apply_function_at("last", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_last_one(name, a, db)

def f_tail_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_tail{}, a), E.apply_function_at("tail", name, False{}, [a], db)):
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
    case A.cypher_list{Nil{}}:
      {==}
    case A.cypher_list{+x0 <> +x1}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}

def f_tail_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_tail{}, args), E.apply_function_at("tail", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_tail_one(name, a, db)

def f_keys_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_keys{}, a), E.apply_function_at("keys", name, False{}, [a], db)):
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
      Equal.cong(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, l => R.eval_ok{A.cypher_list{l}}, R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(x0)), SF.key_strings(x0), keys_ok(x0))
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      alive_right(String.starts_with(x0, "deleted:"), R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(x2)), SF.key_strings(x2), keys_ok(x2))
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      alive_right(String.starts_with(x0, "deleted:"), R.runtime_list_map(String, A.CypherValue, key => A.cypher_string{key}, R.map_keys(x4)), SF.key_strings(x4), keys_ok(x4))
    case A.cypher_path{+x0}:
      {==}

def f_keys_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_keys{}, args), E.apply_function_at("keys", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_keys_one(name, a, db)

def f_labels_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_labels{}, a), E.apply_function_at("labels", name, False{}, [a], db)):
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
      alive_right(String.starts_with(x0, "deleted:"), R.runtime_list_map(String, A.CypherValue, label => A.cypher_string{label}, x1), SF.strings(x1), strings_ok(x1))
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      {==}
    case A.cypher_path{+x0}:
      {==}

def f_labels_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_labels{}, args), E.apply_function_at("labels", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_labels_one(name, a, db)

def f_type_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_type{}, a), E.apply_function_at("type", name, False{}, [a], db)):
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

def f_type_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_type{}, args), E.apply_function_at("type", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_type_one(name, a, db)

def f_coalesce_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_coalesce{}, args), E.apply_function_at("coalesce", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case +a <> +rest:
      coalesce_ok(a <> rest)

def f_nodes_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_nodes{}, a), E.apply_function_at("nodes", name, False{}, [a], db)):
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
      Equal.cong(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, l => R.eval_ok{A.cypher_list{l}}, R.path_nodes(x0), SF.path_nodes(x0), nodes_ok(x0))

def f_nodes_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_nodes{}, args), E.apply_function_at("nodes", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_nodes_one(name, a, db)

def f_relationships_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_relationships{}, a), E.apply_function_at("relationships", name, False{}, [a], db)):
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
      Equal.cong(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, l => R.eval_ok{A.cypher_list{l}}, R.path_relationships(x0), SF.path_relationships(x0), rels_ok(x0))

def f_relationships_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_relationships{}, args), E.apply_function_at("relationships", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_relationships_one(name, a, db)

def f_length_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_length{}, a), E.apply_function_at("length", name, False{}, [a], db)):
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
      Equal.cong(U32, R.CypherEval<A.CypherValue>, n => R.eval_ok{A.int(n)}, R.runtime_list_length(A.CypherValue, R.path_relationships(x0)), SF.count(SF.path_relationships(x0)), length_ok(x0))

def f_length_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_length{}, args), E.apply_function_at("length", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_length_one(name, a, db)

def f_abs_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_abs{}, a), E.apply_function_at("abs", name, False{}, [a], db)):
  match a:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      abs_int(W.i64_is_neg(x0), x0)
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

def f_abs_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_abs{}, args), E.apply_function_at("abs", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_abs_one(name, a, db)

def f_sign_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_sign{}, a), E.apply_function_at("sign", name, False{}, [a], db)):
  match a:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      sign_int(W.i64_cmp(x0, W.W64{0, 0}))
    case A.cypher_float{+x0}:
      sign_float(FL.lt(x0, FL.F64{0, 0}), FL.gt(x0, FL.F64{0, 0}))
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

def f_sign_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_sign{}, args), E.apply_function_at("sign", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_sign_one(name, a, db)

def f_to_boolean_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_to_boolean{}, a), E.apply_function_at("toboolean", name, False{}, [a], db)):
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
      text_truth_ok(String.eq(String.to_lower(String.trim(x0)), "true"), String.eq(String.to_lower(String.trim(x0)), "false"))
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

def f_to_boolean_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_to_boolean{}, args), E.apply_function_at("toboolean", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_to_boolean_one(name, a, db)

def f_to_lower_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_to_lower{}, a), E.apply_function_at("tolower", name, False{}, [a], db)):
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

def f_to_lower_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_to_lower{}, args), E.apply_function_at("tolower", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_to_lower_one(name, a, db)

def f_reverse_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_reverse{}, a), E.apply_function_at("reverse", name, False{}, [a], db)):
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

def f_reverse_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_reverse{}, args), E.apply_function_at("reverse", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_reverse_one(name, a, db)

def f_to_string_one(+name: String, +a: A.CypherValue, +db: R.CypherDatabase) -> O.Right(SF.one(SF.f_to_string{}, a), E.apply_function_at("tostring", name, False{}, [a], db)):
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
      shown_ok(T.show_temporal(A.cypher_date{x0}))
    case A.cypher_time{+x0, +x1}:
      shown_ok(T.show_temporal(A.cypher_time{x0, x1}))
    case A.cypher_local_time{+x0}:
      shown_ok(T.show_temporal(A.cypher_local_time{x0}))
    case A.cypher_local_datetime{+x0, +x1}:
      shown_ok(T.show_temporal(A.cypher_local_datetime{x0, x1}))
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      shown_ok(T.show_temporal(A.cypher_datetime{x0, x1, x2, x3}))
    case A.cypher_duration{+x0}:
      shown_ok(T.show_temporal(A.cypher_duration{x0}))
    case A.cypher_point{+x0}:
      Unit{}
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

def f_to_string_right(+name: String, args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(SF.apply(SF.f_to_string{}, args), E.apply_function_at("tostring", name, False{}, args, db)):
  match args:
    case Nil{}:
      {==}
    case A.cypher_null{} <> _ <> _:
      {==}
    case A.cypher_bool{+x0} <> _ <> _:
      {==}
    case A.cypher_integer{+x0} <> _ <> _:
      {==}
    case A.cypher_float{+x0} <> _ <> _:
      {==}
    case A.cypher_string{+x0} <> _ <> _:
      {==}
    case A.cypher_bytes{+x0} <> _ <> _:
      {==}
    case A.cypher_date{+x0} <> _ <> _:
      {==}
    case A.cypher_time{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_local_time{+x0} <> _ <> _:
      {==}
    case A.cypher_local_datetime{+x0, +x1} <> _ <> _:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3} <> _ <> _:
      {==}
    case A.cypher_duration{+x0} <> _ <> _:
      {==}
    case A.cypher_point{+x0} <> _ <> _:
      {==}
    case A.cypher_list{+x0} <> _ <> _:
      {==}
    case A.cypher_map{+x0} <> _ <> _:
      {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}} <> _ <> _:
      {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}} <> _ <> _:
      {==}
    case A.cypher_path{+x0} <> _ <> _:
      {==}
    case +a <> Nil{}:
      f_to_string_one(name, a, db)

# end

# --- by name ------------------------------------------------------------------------
# gen: chain_cases
def chain_16(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "tostring") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_to_string{}}, None{}), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "tostring", N.string_eq(String.to_lower(name), "tostring", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "tostring"), ec))) : O.Right(SF.apply(SF.f_to_string{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_to_string_right(name, args, db)
    case False{}:
      told_right(E.apply_function(name, False{}, args, db))

def chain_15(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "reverse") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{})), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "reverse", N.string_eq(String.to_lower(name), "reverse", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "reverse"), ec))) : O.Right(SF.apply(SF.f_reverse{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_reverse_right(name, args, db)
    case False{}:
      chain_16(String.eq(String.to_lower(name), "tostring"), name, args, db, {==})

def chain_14(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "tolower") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{}))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "tolower", N.string_eq(String.to_lower(name), "tolower", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "tolower"), ec))) : O.Right(SF.apply(SF.f_to_lower{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_to_lower_right(name, args, db)
    case False{}:
      chain_15(String.eq(String.to_lower(name), "reverse"), name, args, db, {==})

def chain_13(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "toboolean") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{})))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "toboolean", N.string_eq(String.to_lower(name), "toboolean", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "toboolean"), ec))) : O.Right(SF.apply(SF.f_to_boolean{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_to_boolean_right(name, args, db)
    case False{}:
      chain_14(String.eq(String.to_lower(name), "tolower"), name, args, db, {==})

def chain_12(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "sign") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{}))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "sign", N.string_eq(String.to_lower(name), "sign", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "sign"), ec))) : O.Right(SF.apply(SF.f_sign{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_sign_right(name, args, db)
    case False{}:
      chain_13(String.eq(String.to_lower(name), "toboolean"), name, args, db, {==})

def chain_11(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "abs") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{})))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "abs", N.string_eq(String.to_lower(name), "abs", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "abs"), ec))) : O.Right(SF.apply(SF.f_abs{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_abs_right(name, args, db)
    case False{}:
      chain_12(String.eq(String.to_lower(name), "sign"), name, args, db, {==})

def chain_10(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "length") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{}))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "length", N.string_eq(String.to_lower(name), "length", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "length"), ec))) : O.Right(SF.apply(SF.f_length{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_length_right(name, args, db)
    case False{}:
      chain_11(String.eq(String.to_lower(name), "abs"), name, args, db, {==})

def chain_9(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "relationships") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_relationships{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "length"), Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{})))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "relationships", N.string_eq(String.to_lower(name), "relationships", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "relationships"), ec))) : O.Right(SF.apply(SF.f_relationships{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_relationships_right(name, args, db)
    case False{}:
      chain_10(String.eq(String.to_lower(name), "length"), name, args, db, {==})

def chain_8(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "nodes") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_nodes{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "relationships"), Some{SF.f_relationships{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "length"), Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{}))))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "nodes", N.string_eq(String.to_lower(name), "nodes", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "nodes"), ec))) : O.Right(SF.apply(SF.f_nodes{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_nodes_right(name, args, db)
    case False{}:
      chain_9(String.eq(String.to_lower(name), "relationships"), name, args, db, {==})

def chain_7(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "coalesce") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_coalesce{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "nodes"), Some{SF.f_nodes{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "relationships"), Some{SF.f_relationships{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "length"), Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{})))))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "coalesce", N.string_eq(String.to_lower(name), "coalesce", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "coalesce"), ec))) : O.Right(SF.apply(SF.f_coalesce{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_coalesce_right(name, args, db)
    case False{}:
      chain_8(String.eq(String.to_lower(name), "nodes"), name, args, db, {==})

def chain_6(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "type") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_type{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "coalesce"), Some{SF.f_coalesce{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "nodes"), Some{SF.f_nodes{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "relationships"), Some{SF.f_relationships{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "length"), Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{}))))))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "type", N.string_eq(String.to_lower(name), "type", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "type"), ec))) : O.Right(SF.apply(SF.f_type{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_type_right(name, args, db)
    case False{}:
      chain_7(String.eq(String.to_lower(name), "coalesce"), name, args, db, {==})

def chain_5(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "labels") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_labels{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "type"), Some{SF.f_type{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "coalesce"), Some{SF.f_coalesce{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "nodes"), Some{SF.f_nodes{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "relationships"), Some{SF.f_relationships{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "length"), Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{})))))))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "labels", N.string_eq(String.to_lower(name), "labels", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "labels"), ec))) : O.Right(SF.apply(SF.f_labels{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_labels_right(name, args, db)
    case False{}:
      chain_6(String.eq(String.to_lower(name), "type"), name, args, db, {==})

def chain_4(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "keys") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_keys{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "labels"), Some{SF.f_labels{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "type"), Some{SF.f_type{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "coalesce"), Some{SF.f_coalesce{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "nodes"), Some{SF.f_nodes{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "relationships"), Some{SF.f_relationships{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "length"), Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{}))))))))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "keys", N.string_eq(String.to_lower(name), "keys", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "keys"), ec))) : O.Right(SF.apply(SF.f_keys{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_keys_right(name, args, db)
    case False{}:
      chain_5(String.eq(String.to_lower(name), "labels"), name, args, db, {==})

def chain_3(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "tail") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_tail{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "keys"), Some{SF.f_keys{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "labels"), Some{SF.f_labels{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "type"), Some{SF.f_type{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "coalesce"), Some{SF.f_coalesce{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "nodes"), Some{SF.f_nodes{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "relationships"), Some{SF.f_relationships{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "length"), Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{})))))))))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "tail", N.string_eq(String.to_lower(name), "tail", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "tail"), ec))) : O.Right(SF.apply(SF.f_tail{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_tail_right(name, args, db)
    case False{}:
      chain_4(String.eq(String.to_lower(name), "keys"), name, args, db, {==})

def chain_2(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "last") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_last{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tail"), Some{SF.f_tail{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "keys"), Some{SF.f_keys{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "labels"), Some{SF.f_labels{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "type"), Some{SF.f_type{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "coalesce"), Some{SF.f_coalesce{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "nodes"), Some{SF.f_nodes{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "relationships"), Some{SF.f_relationships{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "length"), Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{}))))))))))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "last", N.string_eq(String.to_lower(name), "last", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "last"), ec))) : O.Right(SF.apply(SF.f_last{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_last_right(name, args, db)
    case False{}:
      chain_3(String.eq(String.to_lower(name), "tail"), name, args, db, {==})

def chain_1(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "head") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_head{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "last"), Some{SF.f_last{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tail"), Some{SF.f_tail{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "keys"), Some{SF.f_keys{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "labels"), Some{SF.f_labels{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "type"), Some{SF.f_type{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "coalesce"), Some{SF.f_coalesce{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "nodes"), Some{SF.f_nodes{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "relationships"), Some{SF.f_relationships{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "length"), Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{})))))))))))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "head", N.string_eq(String.to_lower(name), "head", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "head"), ec))) : O.Right(SF.apply(SF.f_head{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_head_right(name, args, db)
    case False{}:
      chain_2(String.eq(String.to_lower(name), "last"), name, args, db, {==})

def chain_0(c: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase, ec: {c == String.eq(String.to_lower(name), "size") : Bool}) -> O.Right(F.of_function(False{}, Bool.pick(Maybe<&2, SF.Function>, c, Some{SF.f_size{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "head"), Some{SF.f_head{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "last"), Some{SF.f_last{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tail"), Some{SF.f_tail{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "keys"), Some{SF.f_keys{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "labels"), Some{SF.f_labels{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "type"), Some{SF.f_type{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "coalesce"), Some{SF.f_coalesce{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "nodes"), Some{SF.f_nodes{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "relationships"), Some{SF.f_relationships{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "length"), Some{SF.f_length{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "abs"), Some{SF.f_abs{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "sign"), Some{SF.f_sign{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "toboolean"), Some{SF.f_to_boolean{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tolower"), Some{SF.f_to_lower{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "reverse"), Some{SF.f_reverse{}}, Bool.pick(Maybe<&2, SF.Function>, String.eq(String.to_lower(name), "tostring"), Some{SF.f_to_string{}}, None{}))))))))))))))))), O.told(E.apply_function(name, False{}, args, db)), args), E.apply_function(name, False{}, args, db)):
  match c:
    case True{}:
      %Equal.sym(String, String.to_lower(name), "size", N.string_eq(String.to_lower(name), "size", Equal.sym(Bool, True{}, String.eq(String.to_lower(name), "size"), ec))) : O.Right(SF.apply(SF.f_size{}, args), E.apply_function_at(_, name, False{}, args, db))
      f_size_right(name, args, db)
    case False{}:
      chain_1(String.eq(String.to_lower(name), "head"), name, args, db, {==})

# end

def known_right(distinct: Bool, +name: String, +args: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> O.Right(F.of_function(distinct, SF.known(String.to_lower(name)), O.told(E.apply_function(name, distinct, args, db)), args), E.apply_function(name, distinct, args, db)):
  match distinct:
    case True{}:
      told_right(E.apply_function(name, True{}, args, db))
    case False{}:
      chain_0(String.eq(String.to_lower(name), "size"), name, args, db, {==})
