import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Order.bend as O
import ./Integer.bend as I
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

type CypherOrder is Data:
  order_lt{}
  order_eq{}
  order_gt{}

# --- Total primitive helpers -------------------------------------------------

def runtime_bool_eq(+left: Bool, +right: Bool) -> Bool:
  Bool.pick(Bool, left, right, Bool.not(right))

def runtime_u32_pred(+value: U32) -> U32:
  U32.sub(value, 1)

def runtime_u32_compare(+left: U32, +right: U32) -> CypherOrder:
  Bool.pick(CypherOrder, U32.is_lt(left, right), order_lt{}, Bool.pick(CypherOrder, U32.is_eq(left, right), order_eq{}, order_gt{}))

def runtime_float_is_nan(+value: FL.F64) -> Bool:
  Bool.not(FL.eq(value, value))

def runtime_float_eq(+left: FL.F64, +right: FL.F64) -> Bool:
  Bool.or(Bool.and(runtime_float_is_nan(left), runtime_float_is_nan(right)), FL.eq(left, right))

def runtime_float_compare_nan(
  left_nan: Bool,
  +right_nan: Bool,
  +left: FL.F64,
  +right: FL.F64
) -> Maybe<&2, CypherOrder>:
  match left_nan:
    case True{}:
      Some{Bool.pick(CypherOrder, right_nan, order_eq{}, order_gt{})}
    case False{}:
      match right_nan:
        case True{}:
          Some{order_lt{}}
        case False{}:
          Some{Bool.pick(CypherOrder, FL.lt(left, right), order_lt{}, Bool.pick(CypherOrder, FL.eq(left, right), order_eq{}, order_gt{}))}

def runtime_float_compare(+left: FL.F64, +right: FL.F64) -> Maybe<&2, CypherOrder>:
  runtime_float_compare_nan(runtime_float_is_nan(left), runtime_float_is_nan(right), left, right)

def runtime_string_compare(+left: String, +right: String) -> CypherOrder:
  match left:
    case SNil{}:
      match right:
        case SNil{}:
          order_eq{}
        case SCon{right_head, right_rest}:
          order_lt{}
    case SCon{left_char, left_rest}:
      match right:
        case SNil{}:
          order_gt{}
        case SCon{right_char, right_rest}:
          Bool.pick(CypherOrder, U32.is_lt(Char.to_u32(left_char), Char.to_u32(right_char)), order_lt{}, Bool.pick(CypherOrder, Char.is_eq(left_char, right_char), runtime_string_compare(left_rest, right_rest), order_gt{}))

def runtime_u32_list_compare(+left: List<&2, U32>, +right: List<&2, U32>) -> CypherOrder:
  match left right:
    case Nil{} Nil{}:
      order_eq{}
    case Nil{} right_head <> right_rest:
      order_lt{}
    case left_head <> left_rest Nil{}:
      order_gt{}
    case left_head <> left_rest right_head <> right_rest:
      Bool.pick(CypherOrder, U32.is_lt(left_head, right_head), order_lt{}, Bool.pick(CypherOrder, U32.is_eq(left_head, right_head), runtime_u32_list_compare(left_rest, right_rest), order_gt{}))

def runtime_order_is_lt(+order: CypherOrder) -> Bool:
  match order:
    case order_lt{}:
      True{}
    case _:
      False{}

def runtime_order_is_eq(+order: CypherOrder) -> Bool:
  match order:
    case order_eq{}:
      True{}
    case _:
      False{}

def runtime_order_is_gt(+order: CypherOrder) -> Bool:
  match order:
    case order_gt{}:
      True{}
    case _:
      False{}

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

def runtime_string_get(+text: String, +index: U32) -> Maybe<&2, Char>:
  match text:
    case SNil{}:
      None{}
    case SCon{head, tail}:
      Bool.pick(Maybe<&2, Char>, U32.is_eq(index, 0), Some{head}, runtime_string_get(tail, runtime_u32_pred(index)))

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

def runtime_string_slice_go(
  +text: String,
  +index: U32,
  +stop: Maybe<&2, U32>,
  +step: U32,
  +acc: String
) -> String:
  match text:
    case SNil{}:
      acc
    case SCon{head, tail}:
      Bool.pick(
        String,
        Bool.or(U32.is_eq(step, 0), slice_stop_reached(stop, index)),
        acc,
        runtime_string_slice_go(tail, U32.add(index, 1), stop, step, Bool.pick(String, U32.is_eq(U32.mod(index, step), 0), String.append(acc, String.from_list([head])), acc))
      )

def runtime_string_slice(
  +text: String,
  +start: U32,
  +stop: Maybe<&2, U32>,
  +step: U32
) -> String:
  runtime_string_slice_go(
    String.drop(text, U32.to_nat(start)),
    0,
    slice_relative_stop(stop, start),
    step,
    ""
  )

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

def index_get(
  base: A.CypherValue,
  index: U32
) -> Maybe<&2, A.CypherValue>:
  match base:
    case A.cypher_list{items}:
      runtime_list_get(A.CypherValue, items, index)
    case A.cypher_string{text}:
      runtime_maybe_fold(Char, Maybe<&2, A.CypherValue>, runtime_string_get(text, index), None{}, char => Some{A.cypher_string{String.from_list([char])}})
    case A.cypher_bytes{bytes}:
      runtime_maybe_fold(U32, Maybe<&2, A.CypherValue>, runtime_list_get(U32, bytes, index), None{}, byte => Some{A.cypher_integer{byte}})
    case _:
      None{}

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

def start_value(+start: Maybe<&2, U32>) -> U32:
  match start:
    case Some{value}:
      value
    case None{}:
      0

def slice_value(
  base: A.CypherValue,
  start: Maybe<&2, U32>,
  +stop: Maybe<&2, U32>,
  +step: U32
) -> Maybe<&2, A.CypherValue>:
  match base:
    case A.cypher_list{items}:
      Some{A.cypher_list{slice_items(A.CypherValue, items, start_value(start), stop, step)}}
    case A.cypher_string{text}:
      Some{A.cypher_string{runtime_string_slice(text, start_value(start), stop, step)}}
    case A.cypher_bytes{bytes}:
      Some{A.cypher_bytes{slice_items(U32, bytes, start_value(start), stop, step)}}
    case _:
      None{}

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
    case A.cypher_negative_integer{_}:
      "integer"
    case A.cypher_wide_integer{_, _, _}:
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
    case A.cypher_wide_integer{_, _, _} _:
      I.integer_eq(left, right)
    case _ A.cypher_wide_integer{_, _, _}:
      I.integer_eq(left, right)
    case A.cypher_integer{left_value} A.cypher_integer{right_value}:
      U32.is_eq(left_value, right_value)
    case A.cypher_negative_integer{left_value} A.cypher_negative_integer{right_value}:
      U32.is_eq(left_value, right_value)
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

def integer_to_float(value: A.CypherValue) -> FL.F64:
  I.integer_to_float(value)

def integer_comparison_order(+comparison: I.CypherIntegerOrder) -> CypherOrder:
  Bool.pick(CypherOrder, I.integer_order_is_lt(comparison), order_lt{}, Bool.pick(CypherOrder, I.integer_order_is_gt(comparison), order_gt{}, order_eq{}))

def runtime_temporal_order(order: Maybe<&2, Cmp>) -> Maybe<&2, CypherOrder>:
  match order:
    case Some{LT{}}:
      Some{order_lt{}}
    case Some{EQ{}}:
      Some{order_eq{}}
    case Some{GT{}}:
      Some{order_gt{}}
    case None{}:
      None{}

def compare_values_non_integer(+left: A.CypherValue, +right: A.CypherValue) -> Maybe<&2, CypherOrder>:
  match left right:
    case A.cypher_integer{left_value} A.cypher_integer{right_value}:
      Some{runtime_u32_compare(left_value, right_value)}
    case A.cypher_negative_integer{left_value} A.cypher_negative_integer{right_value}:
      Some{runtime_u32_compare(right_value, left_value)}
    case A.cypher_negative_integer{_} A.cypher_integer{_}:
      Some{order_lt{}}
    case A.cypher_integer{_} A.cypher_negative_integer{_}:
      Some{order_gt{}}
    case A.cypher_negative_integer{left_value} A.cypher_float{right_value}:
      runtime_float_compare(FL.sub(FL.F64{0, 0}, FL.from_u32(left_value)), right_value)
    case A.cypher_float{left_value} A.cypher_negative_integer{right_value}:
      runtime_float_compare(left_value, FL.sub(FL.F64{0, 0}, FL.from_u32(right_value)))
    case A.cypher_wide_integer{_, _, _} A.cypher_float{right_value}:
      runtime_float_compare(I.integer_to_float(left), right_value)
    case A.cypher_float{left_value} A.cypher_wide_integer{_, _, _}:
      runtime_float_compare(left_value, I.integer_to_float(right))
    case A.cypher_integer{left_value} A.cypher_float{right_value}:
      runtime_float_compare(FL.from_u32(left_value), right_value)
    case A.cypher_float{left_value} A.cypher_integer{right_value}:
      runtime_float_compare(left_value, FL.from_u32(right_value))
    case A.cypher_float{left_value} A.cypher_float{right_value}:
      runtime_float_compare(left_value, right_value)
    case A.cypher_string{left_value} A.cypher_string{right_value}:
      Some{runtime_string_compare(left_value, right_value)}
    case A.cypher_bytes{left_value} A.cypher_bytes{right_value}:
      Some{runtime_u32_list_compare(left_value, right_value)}
    case A.cypher_date{_} A.cypher_date{_}:
      runtime_temporal_order(T.temporal_order(False{}, left, right))
    case A.cypher_time{_, _} A.cypher_time{_, _}:
      runtime_temporal_order(T.temporal_order(False{}, left, right))
    case A.cypher_local_time{_} A.cypher_local_time{_}:
      runtime_temporal_order(T.temporal_order(False{}, left, right))
    case A.cypher_local_datetime{_, _} A.cypher_local_datetime{_, _}:
      runtime_temporal_order(T.temporal_order(False{}, left, right))
    case A.cypher_datetime{_, _, _, _} A.cypher_datetime{_, _, _, _}:
      runtime_temporal_order(T.temporal_order(False{}, left, right))
    case A.cypher_bool{left_value} A.cypher_bool{right_value}:
      Some{Bool.pick(CypherOrder, runtime_bool_eq(left_value, right_value), order_eq{}, Bool.pick(CypherOrder, left_value, order_gt{}, order_lt{}))}
    case _ _:
      None{}

def compare_values(+left: A.CypherValue, +right: A.CypherValue) -> Maybe<&2, CypherOrder>:
  Bool.pick(
    Maybe<&2, CypherOrder>,
    Bool.and(I.is_integer(left), I.is_integer(right)),
    runtime_maybe_fold(I.CypherIntegerOrder, Maybe<&2, CypherOrder>, I.integer_compare(left, right), None{}, comparison => Some{integer_comparison_order(comparison)}),
    compare_values_non_integer(left, right)
  )

def scalar_string(+value: A.CypherValue) -> Maybe<&2, String>:
  match value:
    case A.cypher_bool{True{}}:
      Some{"true"}
    case A.cypher_bool{False{}}:
      Some{"false"}
    case A.cypher_integer{number}:
      Some{U32.show(number)}
    case A.cypher_negative_integer{magnitude}:
      Some{"-" ++ U32.show(magnitude)}
    case A.cypher_wide_integer{_, _, _}:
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

def value_is_true(value: A.CypherValue) -> Bool:
  match value:
    case A.cypher_bool{True{}}:
      True{}
    case _:
      False{}

def type_error(+expected: String, +value: A.CypherValue) -> CypherEval<A.CypherValue>:
  eval_error{runtime_type_error{expected, value_type(value)}}

# --- Runtime laws ------------------------------------------------------------

law empty_runtime_is_inhabited:
  {empty_database() == cypher_database{Nil{}, Nil{}} : CypherDatabase}

def empty_runtime_is_inhabited():
  {==}

law environment_shadowing_is_deterministic:
  {env_get("x", env_set("x", A.cypher_integer{2}, env_set("x", A.cypher_integer{1}, Nil{}))) == Some{A.cypher_integer{2}} : Maybe<&2, A.CypherValue>}

def environment_shadowing_is_deterministic():
  {==}

law graph_lookup_is_by_id:
  {node_get_by_id("n", cypher_database{[A.cypher_node_value{"n", ["Person"], Nil{}}], Nil{}}) == Some{A.cypher_node_value{"n", ["Person"], Nil{}}} : Maybe<&2, A.CypherNodeValue>}

def graph_lookup_is_by_id():
  {==}

law missing_property_is_nullable:
  {property_get(A.cypher_map{Nil{}}, "missing") == None{} : Maybe<&2, A.CypherValue>}

def missing_property_is_nullable():
  {==}

law null_properties_are_dropped:
  {map_entries_without_null([
    A.cypher_map_entry{"id", A.cypher_integer{12}},
    A.cypher_map_entry{"name", A.cypher_null{}},
  ]) == [A.cypher_map_entry{"id", A.cypher_integer{12}}] : List<&2, A.CypherMapEntry>}

def null_properties_are_dropped():
  {==}

law fresh_id_skips_existing_entities:
  {database_fresh_id(cypher_database{
    [A.cypher_node_value{"n0", Nil{}, Nil{}}, A.cypher_node_value{"n7", Nil{}, Nil{}}],
    [A.cypher_relationship_value{"r3", "T", "n0", "n7", Nil{}}],
  }) == 8 : U32}

def fresh_id_skips_existing_entities():
  {==}

law env_set_replaces_in_declaration_order:
  {env_set("b", A.cypher_integer{2}, env_set("a", A.cypher_integer{1}, env_set("b", A.cypher_integer{9}, Nil{}))) == [
    cypher_binding{"b", A.cypher_integer{2}},
    cypher_binding{"a", A.cypher_integer{1}},
  ] : List<&2, CypherBinding>}

def env_set_replaces_in_declaration_order():
  {==}

law list_index_is_total:
  {index_get(A.cypher_list{[A.cypher_integer{7}]}, 9) == None{} : Maybe<&2, A.CypherValue>}

def list_index_is_total():
  {==}

law positive_slice_preserves_order:
  {slice_value(A.cypher_list{[A.cypher_integer{0}, A.cypher_integer{1}, A.cypher_integer{2}, A.cypher_integer{3}, A.cypher_integer{4}]}, Some{1}, Some{5}, 2) == Some{A.cypher_list{[A.cypher_integer{1}, A.cypher_integer{3}]}} : Maybe<&2, A.CypherValue>}

def positive_slice_preserves_order():
  {==}

law slice_end_is_exclusive:
  {slice_value(
    A.cypher_list{
      [
        A.cypher_integer{0},
        A.cypher_integer{1},
        A.cypher_integer{2},
        A.cypher_integer{3},
      ]
    },
    Some{1},
    Some{3},
    1
  ) == Some{A.cypher_list{
    [A.cypher_integer{1}, A.cypher_integer{2}]
  }} : Maybe<&2, A.CypherValue>}

def slice_end_is_exclusive():
  {==}

law signed_integer_equality:
  {[
    value_eq(A.cypher_negative_integer{42}, A.cypher_negative_integer{42}),
    value_eq(A.cypher_negative_integer{42}, A.cypher_integer{42}),
  ] == [True{}, False{}] : List<&2, Bool>}

def signed_integer_equality():
  {==}

law signed_integer_order:
  {[
    compare_values(A.cypher_negative_integer{42}, A.cypher_integer{0}),
    compare_values(A.cypher_negative_integer{3}, A.cypher_negative_integer{2}),
  ] == [Some{order_lt{}}, Some{order_lt{}}] : List<&2, Maybe<&2, CypherOrder>>}

def signed_integer_order():
  {==}

law wide_value_equality:
  {[
    value_eq(A.cypher_wide_integer{False{}, 1, 0}, A.cypher_wide_integer{False{}, 1, 0}),
    value_eq(A.cypher_wide_integer{False{}, 1, 0}, A.cypher_integer{0}),
  ] == [True{}, False{}] : List<&2, Bool>}

def wide_value_equality():
  {==}

law wide_value_order:
  {[
    compare_values(A.cypher_wide_integer{True{}, 2147483648, 0}, A.cypher_integer{0}),
    compare_values(A.cypher_wide_integer{False{}, 1, 0}, A.cypher_negative_integer{1}),
  ] == [Some{order_lt{}}, Some{order_gt{}}] : List<&2, Maybe<&2, CypherOrder>>}

def wide_value_order():
  {==}

law nested_value_equality:
  {value_eq(A.cypher_list{[A.cypher_integer{1}, A.cypher_string{"x"}]}, A.cypher_list{[A.cypher_integer{1}, A.cypher_string{"x"}]}) == True{} : Bool}

def nested_value_equality():
  {==}

law path_projection_preserves_entity_order:
  {path_nodes([A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}}, A.cypher_relationship{A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}}, A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}}]) == [A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}}, A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}}] : List<&2, A.CypherValue>}

def path_projection_preserves_entity_order():
  {==}

law map_equality_ignores_entry_order:
  {value_eq(
    A.cypher_map{
      [A.cypher_map_entry{"a", A.cypher_integer{1}}, A.cypher_map_entry{"b", A.cypher_integer{2}}]
    },
    A.cypher_map{
      [A.cypher_map_entry{"b", A.cypher_integer{2}}, A.cypher_map_entry{"a", A.cypher_integer{1}}]
    }
  ) == True{} : Bool}

def map_equality_ignores_entry_order():
  {==}
