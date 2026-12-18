import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Order.bend as O
import ./Integer.bend as I
import ./Word64.bend as W
import ./Temporal.bend as T

# Immutable openCypher runtime values and total graph/property primitives.
#
# The database, association-list environment, parameters, and evaluation result
# types in this file are the complete public runtime contract used by ExprEval.
# Every fallible operation is represented by CypherEvalError; no operation
# traps, mutates a graph, reads a clock, or performs IO.

# --- Public runtime model ----------------------------------------------------

type CypherBinding is Data:
  cypher_binding{name: String, value: A.CypherValue}

type CypherDatabase is Data:
  cypher_database{
    nodes: List<&2, A.CypherNodeValue>,
    relationships: List<&2, A.CypherRelationshipValue>,
  }

type CypherRuntimeError is Data:
  runtime_fuel_exhausted{}
  runtime_unbound_variable{name: String}
  runtime_missing_parameter{name: String}
  runtime_variable_bound{name: String}
  runtime_type_error{expected: String, actual: String}
  runtime_unknown_function{name: String}
  runtime_procedure_error{name: String}
  runtime_parse_error{message: String, offset: U32}
  runtime_transaction_error{message: String}
  runtime_function_arity{name: String, expected: U32, actual: U32}
  runtime_argument_error{name: String, message: String}
  runtime_distinct_non_aggregate{name: String}
  runtime_division_by_zero{}
  runtime_integer_overflow{}
  runtime_invalid_index{}
  runtime_invalid_slice{reason: String}
  runtime_missing_graph_entity{kind: String, id: String}
  runtime_entity_in_use{kind: String, id: String}
  runtime_non_boolean{actual: String}
  runtime_unsupported_expression{}
  runtime_unsupported_pattern{}
  runtime_star_projection{}
  runtime_invalid_aggregate{name: String}
  runtime_incomparable_values{left: String, right: String}
  runtime_semantic_error{category: String, detail: String}

type CypherEval<A: Data> is Data:
  eval_ok{value: A}
  eval_error{error: CypherRuntimeError}

# an error's category, by the TCK's names (its message is not specified)
def error_category(error: CypherRuntimeError) -> String:
  match error:
    case runtime_parse_error{_, _}:
      "SyntaxError"
    case runtime_missing_parameter{_}:
      "ParameterMissing"
    case runtime_type_error{_, _}:
      "TypeError"
    case runtime_non_boolean{_}:
      "TypeError"
    case runtime_invalid_index{}:
      "TypeError"
    case runtime_invalid_slice{_}:
      "TypeError"
    case runtime_division_by_zero{}:
      "ArithmeticError"
    case runtime_integer_overflow{}:
      "ArithmeticError"
    case runtime_missing_graph_entity{_, _}:
      "EntityNotFound"
    case runtime_function_arity{_, _, _}:
      "ArgumentError"
    case runtime_argument_error{_, _}:
      "ArgumentError"
    case runtime_unknown_function{_}:
      "SyntaxError"
    case runtime_invalid_aggregate{_}:
      "ArgumentError"
    case runtime_distinct_non_aggregate{_}:
      "ArgumentError"
    case runtime_procedure_error{_}:
      "ProcedureError"
    case runtime_incomparable_values{_, _}:
      "TypeError"
    case runtime_entity_in_use{_, _}:
      "ConstraintVerificationFailed"
    case runtime_unbound_variable{_}:
      "SyntaxError"
    case runtime_variable_bound{_}:
      "SyntaxError"
    case runtime_transaction_error{_}:
      "SemanticError"
    case runtime_fuel_exhausted{}:
      "SemanticError"
    case runtime_unsupported_expression{}:
      "SemanticError"
    case runtime_unsupported_pattern{}:
      "SemanticError"
    case runtime_star_projection{}:
      "SyntaxError"
    case runtime_semantic_error{category, _}:
      category

# --- Total primitive helpers -------------------------------------------------

def runtime_bool_eq(+left: Bool, +right: Bool) -> Bool:
  Bool.pick(Bool, left, right, Bool.not(right))

def runtime_u32_pred(+value: U32) -> U32:
  U32.sub(value, 1)

def runtime_u32_compare(+left: U32, +right: U32) -> Cmp:
  Bool.pick(Cmp, U32.is_lt(left, right), LT{}, Bool.pick(Cmp, U32.is_eq(left, right), EQ{}, GT{}))

def runtime_float_is_nan(+value: FL.F64) -> Bool:
  FL.is_nan(value)

def runtime_float_eq(+left: FL.F64, +right: FL.F64) -> Bool:
  Bool.or(Bool.and(runtime_float_is_nan(left), runtime_float_is_nan(right)), FL.eq(left, right))

def runtime_float_compare_nan(
  left_nan: Bool,
  +right_nan: Bool,
  +left: FL.F64,
  +right: FL.F64
) -> Maybe<&2, Cmp>:
  match left_nan:
    case True{}:
      Some{Bool.pick(Cmp, right_nan, EQ{}, GT{})}
    case False{}:
      match right_nan:
        case True{}:
          Some{LT{}}
        case False{}:
          Some{Bool.pick(Cmp, FL.lt(left, right), LT{}, Bool.pick(Cmp, FL.eq(left, right), EQ{}, GT{}))}

def runtime_float_compare(+left: FL.F64, +right: FL.F64) -> Maybe<&2, Cmp>:
  runtime_float_compare_nan(runtime_float_is_nan(left), runtime_float_is_nan(right), left, right)

def runtime_string_compare(+left: String, +right: String) -> Cmp:
  match left:
    case SNil{}:
      match right:
        case SNil{}:
          EQ{}
        case SCon{right_head, right_rest}:
          LT{}
    case SCon{left_char, left_rest}:
      match right:
        case SNil{}:
          GT{}
        case SCon{right_char, right_rest}:
          Bool.pick(Cmp, U32.is_lt(Char.to_u32(left_char), Char.to_u32(right_char)), LT{}, Bool.pick(Cmp, Char.is_eq(left_char, right_char), runtime_string_compare(left_rest, right_rest), GT{}))

def runtime_u32_list_compare(+left: List<&2, U32>, +right: List<&2, U32>) -> Cmp:
  match left right:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} right_head <> right_rest:
      LT{}
    case left_head <> left_rest Nil{}:
      GT{}
    case left_head <> left_rest right_head <> right_rest:
      Bool.pick(Cmp, U32.is_lt(left_head, right_head), LT{}, Bool.pick(Cmp, U32.is_eq(left_head, right_head), runtime_u32_list_compare(left_rest, right_rest), GT{}))

def runtime_maybe_fold(
  ~A: Data,
  B: Data,
  +value: Maybe<&2, A>,
  +none: B,
  some: A -> B
) -> B:
  match value:
    case None{}:
      none
    case Some{item}:
      some(item)

def runtime_list_eq(
  ~A: Data,
  ~eq_value: A -> A -> Bool,
  +left: List<&2, A>,
  +right: List<&2, A>
) -> Bool:
  match left right:
    case Nil{} Nil{}:
      True{}
    case Nil{} right_head <> right_rest:
      False{}
    case left_head <> left_rest Nil{}:
      False{}
    case left_head <> left_rest right_head <> right_rest:
      Bool.pick(Bool, eq_value(left_head, right_head), runtime_list_eq(A, eq_value, left_rest, right_rest), False{})

def runtime_list_member(
  ~A: Data,
  ~eq_value: A -> A -> Bool,
  +value: A,
  +items: List<&2, A>
) -> Bool:
  match items:
    case Nil{}:
      False{}
    case head <> rest:
      Bool.pick(Bool, eq_value(value, head), True{}, runtime_list_member(A, eq_value, value, rest))

def runtime_list_get(
  ~A: Data,
  +items: List<&2, A>,
  +index: U32
) -> Maybe<&2, A>:
  match items index:
    case Nil{} _:
      None{}
    case head <> _ 0:
      Some{head}
    case _ <> rest _:
      runtime_list_get(A, rest, runtime_u32_pred(index))

def runtime_list_drop(
  ~A: Data,
  +items: List<&2, A>,
  +count: U32
) -> List<&2, A>:
  match items count:
    case Nil{} _:
      Nil{}
    case _ 0:
      items
    case _ <> rest _:
      runtime_list_drop(A, rest, runtime_u32_pred(count))

def runtime_list_length(
  ~A: Data,
  +items: List<&2, A>
) -> U32:
  match items:
    case Nil{}:
      0
    case _ <> rest:
      U32.add(1, runtime_list_length(A, rest))

def runtime_list_last(
  ~A: Data,
  +items: List<&2, A>
) -> Maybe<&2, A>:
  match items:
    case Nil{}:
      None{}
    case head <> Nil{}:
      Some{head}
    case _ <> rest:
      runtime_list_last(A, rest)

def runtime_string_length(+text: String) -> U32:
  U32.from_nat(String.length(text))

# --- Constructors and association lists -------------------------------------

def empty_database() -> CypherDatabase:
  cypher_database{Nil{}, Nil{}}

# the value of a successful evaluation, passed on; an error is passed through
def eval_bind(A: Data, B: Data, +result: CypherEval<A>, next: A -> CypherEval<B>) -> CypherEval<B>:
  match result:
    case eval_error{error}:
      eval_error{error}
    case eval_ok{value}:
      next(value)

# a parameter binding (the TCK files tools/tck.py generates use it)
def binding(name: String, value: A.CypherValue) -> CypherBinding:
  cypher_binding{name, value}

def env_get(+name: String, env: List<&2, CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match env:
    case Nil{}:
      None{}
    case cypher_binding{key, value} <> rest:
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(name, key), Some{value}, env_get(name, rest))

def env_set_go(
  +name: String,
  +value: A.CypherValue,
  env: List<&2, CypherBinding>
) -> List<&2, CypherBinding>:
  match env:
    case Nil{}:
      [cypher_binding{name, value}]
    case cypher_binding{+key, old_value} <> +rest:
      Bool.pick(
        List<&2, CypherBinding>,
        String.eq(name, key),
        cypher_binding{name, value} <> rest,
        cypher_binding{key, old_value} <> env_set_go(name, value, rest)
      )

def env_set(
  name: String,
  value: A.CypherValue,
  env: List<&2, CypherBinding>
) -> List<&2, CypherBinding>:
  env_set_go(name, value, env)

def map_get(
  +key: String,
  +entries: List<&2, A.CypherMapEntry>
) -> Maybe<&2, A.CypherValue>:
  match entries:
    case Nil{}:
      None{}
    case A.cypher_map_entry{entry_key, value} <> rest:
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(key, entry_key), Some{value}, map_get(key, rest))

# whether a key is among a map's entries
def map_has(+key: String, entries: List<&2, A.CypherMapEntry>) -> Bool:
  match entries:
    case Nil{}:
      False{}
    case A.cypher_map_entry{entry_key, _} <> rest:
      Bool.pick(Bool, String.eq(key, entry_key), True{}, map_has(key, rest))

def map_entries_without_null(+entries: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match entries:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry{_, A.cypher_null{}} <> rest:
      map_entries_without_null(rest)
    case entry <> rest:
      entry <> map_entries_without_null(rest)

# --- Fresh entity ids ---------------------------------------------------------

def create_id_suffix_number(+id: String, +prefix: String) -> Maybe<&2, U32>:
  Bool.pick(
    Maybe<&2, U32>,
    String.starts_with(id, prefix),
    U32.read(String.drop(id, 1n)),
    None{}
  )

def node_id_max_go(
  nodes: List<&2, A.CypherNodeValue>,
  +best: U32
) -> U32:
  match nodes:
    case Nil{}:
      best
    case A.cypher_node_value{+id, _, _} <> rest:
      +next : U32 = runtime_maybe_fold(
        U32,
        U32,
        create_id_suffix_number(id, "n"),
        best,
        +number => Bool.pick(U32, U32.is_lt(best, number), number, best)
      )
      node_id_max_go(rest, next)

def relationship_id_max_go(
  relationships: List<&2, A.CypherRelationshipValue>,
  +best: U32
) -> U32:
  match relationships:
    case Nil{}:
      best
    case A.cypher_relationship_value{+id, _, _, _, _} <> rest:
      +next : U32 = runtime_maybe_fold(
        U32,
        U32,
        create_id_suffix_number(id, "r"),
        best,
        +number => Bool.pick(U32, U32.is_lt(best, number), number, best)
      )
      relationship_id_max_go(rest, next)

def database_fresh_id(db: CypherDatabase) -> U32:
  match db:
    case cypher_database{+nodes, +relationships}:
      +node_max = node_id_max_go(nodes, 0)
      +rel_max = relationship_id_max_go(relationships, 0)
      U32.add(Bool.pick(U32, U32.is_lt(node_max, rel_max), rel_max, node_max), 1)

def runtime_list_map(
  ~A: Data,
  ~B: Data,
  ~f: A -> B,
  +items: List<&2, A>
) -> List<&2, B>:
  match items:
    case Nil{}:
      Nil{}
    case head <> rest:
      f(head) <> runtime_list_map(~A, ~B, ~f, rest)

def map_key(entry: A.CypherMapEntry) -> String:
  match entry:
    case A.cypher_map_entry{key, _}:
      key

def map_keys(+entries: List<&2, A.CypherMapEntry>) -> List<&2, String>:
  runtime_list_map(A.CypherMapEntry, String, map_key, entries)

# --- Graph lookup ------------------------------------------------------------

def node_list_get(
  +id: String,
  +nodes: List<&2, A.CypherNodeValue>
) -> Maybe<&2, A.CypherNodeValue>:
  match nodes:
    case Nil{}:
      None{}
    case node <> rest:
      match node:
        case A.cypher_node_value{node_id, labels, properties}:
          Bool.pick(Maybe<&2, A.CypherNodeValue>, String.eq(id, node_id), Some{A.cypher_node_value{node_id, labels, properties}}, node_list_get(id, rest))

def node_get_by_id(
  id: String,
  db: CypherDatabase
) -> Maybe<&2, A.CypherNodeValue>:
  match db:
    case cypher_database{nodes, _}:
      node_list_get(id, nodes)

def relationship_list_get(
  +id: String,
  +relationships: List<&2, A.CypherRelationshipValue>
) -> Maybe<&2, A.CypherRelationshipValue>:
  match relationships:
    case Nil{}:
      None{}
    case relationship <> rest:
      match relationship:
        case A.cypher_relationship_value{rel_id, kind, start, end, properties}:
          Bool.pick(Maybe<&2, A.CypherRelationshipValue>, String.eq(id, rel_id), Some{A.cypher_relationship_value{rel_id, kind, start, end, properties}}, relationship_list_get(id, rest))

def relationship_get_by_id(
  id: String,
  db: CypherDatabase
) -> Maybe<&2, A.CypherRelationshipValue>:
  match db:
    case cypher_database{_, relationships}:
      relationship_list_get(id, relationships)

# --- Properties and collection access ---------------------------------------

def node_property_get(
  +node: A.CypherNodeValue,
  +key: String
) -> Maybe<&2, A.CypherValue>:
  match node:
    case A.cypher_node_value{_, _, properties}:
      map_get(key, properties)

def relationship_property_get(
  +relationship: A.CypherRelationshipValue,
  +key: String
) -> Maybe<&2, A.CypherValue>:
  match relationship:
    case A.cypher_relationship_value{_, _, _, _, properties}:
      map_get(key, properties)

def property_get(
  base: A.CypherValue,
  key: String
) -> Maybe<&2, A.CypherValue>:
  match base:
    case A.cypher_map{entries}:
      map_get(key, entries)
    case A.cypher_node{node}:
      node_property_get(node, key)
    case A.cypher_relationship{relationship}:
      relationship_property_get(relationship, key)
    case _:
      T.temporal_property(base, key)

def slice_relative_stop(
  +stop: Maybe<&2, U32>,
  +start: U32
) -> Maybe<&2, U32>:
  match stop:
    case None{}:
      None{}
    case Some{+end}:
      Bool.pick(
        Maybe<&2, U32>,
        U32.is_ge(end, start),
        Some{U32.sub(end, start)},
        Some{0}
      )

def slice_stop_reached(
  +stop: Maybe<&2, U32>,
  +index: U32
) -> Bool:
  match stop:
    case None{}:
      False{}
    case Some{end}:
      U32.is_ge(index, end)

def runtime_string_head(+text: String) -> Maybe<&2, Char>:
  match text:
    case SNil{}:
      None{}
    case SCon{head, _}:
      Some{head}

def runtime_string_last(+text: String) -> Maybe<&2, Char>:
  match text:
    case SNil{}:
      None{}
    case SCon{head, SNil{}}:
      Some{head}
    case SCon{_, tail}:
      runtime_string_last(tail)

def runtime_string_tail(+text: String) -> String:
  match text:
    case SNil{}:
      ""
    case SCon{_, tail}:
      tail

def slice_items_go(
  ~A: Data,
  +items: List<&2, A>,
  +index: U32,
  +stop: Maybe<&2, U32>,
  +step: U32,
  +acc: List<&2, A>
) -> List<&2, A>:
  match items:
    case Nil{}:
      List.reverse(&2, A, acc)
    case head <> tail:
      Bool.pick(
        List<&2, A>,
        Bool.or(U32.is_eq(step, 0), slice_stop_reached(stop, index)),
        List.reverse(&2, A, acc),
        slice_items_go(A, tail, U32.add(index, 1), stop, step, Bool.pick(List<&2, A>, U32.is_eq(U32.mod(index, step), 0), head <> acc, acc))
      )

def slice_items(
  ~A: Data,
  +items: List<&2, A>,
  +start: U32,
  +stop: Maybe<&2, U32>,
  +step: U32
) -> List<&2, A>:
  slice_items_go(
    A,
    runtime_list_drop(A, items, start),
    0,
    slice_relative_stop(stop, start),
    step,
    Nil{}
  )

def size_value(value: A.CypherValue) -> Maybe<&2, U32>:
  match value:
    case A.cypher_string{text}:
      Some{runtime_string_length(text)}
    case A.cypher_list{items}:
      Some{runtime_list_length(A.CypherValue, items)}
    case A.cypher_bytes{bytes}:
      Some{runtime_list_length(U32, bytes)}
    case A.cypher_map{entries}:
      Some{runtime_list_length(A.CypherMapEntry, entries)}
    case A.cypher_path{items}:
      Some{runtime_list_length(A.CypherValue, items)}
    case _:
      None{}

def head_value(value: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match value:
    case A.cypher_list{items}:
      List.head(&2, A.CypherValue, items)
    case A.cypher_string{text}:
      runtime_maybe_fold(Char, Maybe<&2, A.CypherValue>, runtime_string_head(text), None{}, char => Some{A.cypher_string{String.from_list([char])}})
    case _:
      None{}

def last_value(value: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match value:
    case A.cypher_list{items}:
      runtime_list_last(A.CypherValue, items)
    case A.cypher_string{text}:
      runtime_maybe_fold(Char, Maybe<&2, A.CypherValue>, runtime_string_last(text), None{}, char => Some{A.cypher_string{String.from_list([char])}})
    case _:
      None{}

def tail_value(value: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match value:
    case A.cypher_list{items}:
      Some{A.cypher_list{List.tail(&2, A.CypherValue, items)}}
    case A.cypher_string{text}:
      Some{A.cypher_string{runtime_string_tail(text)}}
    case _:
      None{}

# --- Value identity, ordering, and rendering --------------------------------

def value_type(+value: A.CypherValue) -> String:
  match value:
    case A.cypher_null{}:
      "null"
    case A.cypher_bool{_}:
      "boolean"
    case A.cypher_integer{_}:
      "integer"
    case A.cypher_float{_}:
      "float"
    case A.cypher_string{_}:
      "string"
    case A.cypher_bytes{_}:
      "bytes"
    case A.cypher_date{_}:
      "date"
    case A.cypher_time{_, _}:
      "time"
    case A.cypher_local_time{_}:
      "local time"
    case A.cypher_local_datetime{_, _}:
      "local datetime"
    case A.cypher_datetime{_, _, _, _}:
      "datetime"
    case A.cypher_duration{_}:
      "duration"
    case A.cypher_point{_}:
      "point"
    case A.cypher_list{_}:
      "list"
    case A.cypher_map{_}:
      "map"
    case A.cypher_node{_}:
      "node"
    case A.cypher_relationship{_}:
      "relationship"
    case A.cypher_path{_}:
      "path"

def value_eq(left: A.CypherValue, right: A.CypherValue) -> Bool:
  match left right:
    case A.cypher_null{} A.cypher_null{}:
      True{}
    case A.cypher_bool{left_value} A.cypher_bool{right_value}:
      runtime_bool_eq(left_value, right_value)
    case A.cypher_integer{left_value} A.cypher_integer{right_value}:
      W.w_eq(left_value, right_value)
    case A.cypher_float{left_value} A.cypher_float{right_value}:
      runtime_float_eq(left_value, right_value)
    case A.cypher_string{left_value} A.cypher_string{right_value}:
      String.eq(left_value, right_value)
    case A.cypher_bytes{left_value} A.cypher_bytes{right_value}:
      runtime_list_eq(U32, U32.is_eq, left_value, right_value)
    case A.cypher_date{_} A.cypher_date{_}:
      T.temporal_eq(left, right)
    case A.cypher_time{_, _} A.cypher_time{_, _}:
      T.temporal_eq(left, right)
    case A.cypher_local_time{_} A.cypher_local_time{_}:
      T.temporal_eq(left, right)
    case A.cypher_local_datetime{_, _} A.cypher_local_datetime{_, _}:
      T.temporal_eq(left, right)
    case A.cypher_datetime{_, _, _, _} A.cypher_datetime{_, _, _, _}:
      T.temporal_eq(left, right)
    case A.cypher_duration{_} A.cypher_duration{_}:
      T.temporal_eq(left, right)
    case A.cypher_point{left_value} A.cypher_point{right_value}:
      String.eq(left_value, right_value)
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}}:
      True{}
    case A.cypher_list{left_head <> left_rest} A.cypher_list{right_head <> right_rest}:
      Bool.and(value_eq(left_head, right_head), value_eq(A.cypher_list{left_rest}, A.cypher_list{right_rest}))
    case A.cypher_map{left_value} A.cypher_map{right_value}:
      Cmp.is_eq(O.compare_values(A.cypher_map{left_value}, A.cypher_map{right_value}))
    case A.cypher_node{A.cypher_node_value{left_id, _, _}} A.cypher_node{A.cypher_node_value{right_id, _, _}}:
      String.eq(left_id, right_id)
    case A.cypher_relationship{A.cypher_relationship_value{left_id, _, _, _, _}} A.cypher_relationship{A.cypher_relationship_value{right_id, _, _, _, _}}:
      String.eq(left_id, right_id)
    case A.cypher_path{Nil{}} A.cypher_path{Nil{}}:
      True{}
    case A.cypher_path{left_head <> left_rest} A.cypher_path{right_head <> right_rest}:
      Bool.and(value_eq(left_head, right_head), value_eq(A.cypher_path{left_rest}, A.cypher_path{right_rest}))
    case _ _:
      False{}

def compare_values(+left: A.CypherValue, +right: A.CypherValue) -> Maybe<&2, Cmp>:
  match left right:
    case A.cypher_integer{left_value} A.cypher_integer{right_value}:
      Some{W.i64_cmp(left_value, right_value)}
    case A.cypher_integer{left_value} A.cypher_float{right_value}:
      Some{FL.i64_cmp_f64(left_value, right_value)}
    case A.cypher_float{left_value} A.cypher_integer{right_value}:
      Some{FL.f64_cmp_i64(left_value, right_value)}
    case A.cypher_float{left_value} A.cypher_float{right_value}:
      runtime_float_compare(left_value, right_value)
    case A.cypher_string{left_value} A.cypher_string{right_value}:
      Some{runtime_string_compare(left_value, right_value)}
    case A.cypher_bytes{left_value} A.cypher_bytes{right_value}:
      Some{runtime_u32_list_compare(left_value, right_value)}
    case A.cypher_date{_} A.cypher_date{_}:
      T.temporal_order(False{}, left, right)
    case A.cypher_time{_, _} A.cypher_time{_, _}:
      T.temporal_order(False{}, left, right)
    case A.cypher_local_time{_} A.cypher_local_time{_}:
      T.temporal_order(False{}, left, right)
    case A.cypher_local_datetime{_, _} A.cypher_local_datetime{_, _}:
      T.temporal_order(False{}, left, right)
    case A.cypher_datetime{_, _, _, _} A.cypher_datetime{_, _, _, _}:
      T.temporal_order(False{}, left, right)
    case A.cypher_bool{left_value} A.cypher_bool{right_value}:
      Some{Bool.pick(Cmp, runtime_bool_eq(left_value, right_value), EQ{}, Bool.pick(Cmp, left_value, GT{}, LT{}))}
    case _ _:
      None{}

def scalar_string(+value: A.CypherValue) -> Maybe<&2, String>:
  match value:
    case A.cypher_bool{True{}}:
      Some{"true"}
    case A.cypher_bool{False{}}:
      Some{"false"}
    case A.cypher_integer{_}:
      Some{I.integer_show(value)}
    case A.cypher_float{number}:
      Some{FL.show(number)}
    case A.cypher_string{text}:
      Some{text}
    case A.cypher_date{_}:
      T.show_temporal(value)
    case A.cypher_time{_, _}:
      T.show_temporal(value)
    case A.cypher_local_time{_}:
      T.show_temporal(value)
    case A.cypher_local_datetime{_, _}:
      T.show_temporal(value)
    case A.cypher_datetime{_, _, _, _}:
      T.show_temporal(value)
    case A.cypher_duration{_}:
      T.show_temporal(value)
    case A.cypher_point{text}:
      Some{text}
    case _:
      None{}

# --- Path projection ---------------------------------------------------------

def path_nodes(items: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_node{node} <> rest:
      A.cypher_node{node} <> path_nodes(rest)
    case _ <> rest:
      path_nodes(rest)

def path_relationships(items: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_relationship{relationship} <> rest:
      A.cypher_relationship{relationship} <> path_relationships(rest)
    case _ <> rest:
      path_relationships(rest)

# a WHERE's verdict on a value: true keeps the row, false and null drop it,
# any other value is a TypeError (a WHERE is a predicate: openCypher 9, "WHERE")
def where_truth(value: A.CypherValue) -> CypherEval<Bool>:
  match value:
    case A.cypher_bool{b}:
      eval_ok{b}
    case A.cypher_null{}:
      eval_ok{False{}}
    case other:
      eval_error{runtime_non_boolean{value_type(other)}}

# the first value a WHERE found that is no truth value, if any (its type)
def where_bad(value: A.CypherValue, bad: Maybe<&2, String>) -> Maybe<&2, String>:
  match value bad:
    case _ Some{t}:
      Some{t}
    case A.cypher_bool{_} None{}:
      None{}
    case A.cypher_null{} None{}:
      None{}
    case other None{}:
      Some{value_type(other)}

def where_rows(bad: Maybe<&2, String>, rows: List<&2, List<&2, CypherBinding>>) -> CypherEval<List<&2, List<&2, CypherBinding>>>:
  match bad:
    case None{}:
      eval_ok{rows}
    case Some{t}:
      eval_error{runtime_non_boolean{t}}

def value_is_true(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_bool{True{}}:
      True{}
    case _:
      False{}

def type_error(+expected: String, +value: A.CypherValue) -> CypherEval<A.CypherValue>:
  eval_error{runtime_type_error{expected, value_type(value)}}
