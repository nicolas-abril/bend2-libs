import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./QueryEval.bend as Q
import ./ProjectionEval.bend as P

# Shared support for generated official-TCK proof laws.

def tck_result_rows(result: Q.CypherQueryResult) -> List<&2, P.CypherProjectedRow>:
  match result:
    case Q.cypher_query_result{_, _, rows}:
      rows

def tck_result_columns(result: Q.CypherQueryResult) -> List<&2, String>:
  match result:
    case Q.cypher_query_result{_, columns, _}:
      columns

def tck_rows_values_go(
  rows: List<&2, P.CypherProjectedRow>,
  +acc: List<&2, List<&2, A.CypherValue>>
) -> List<&2, List<&2, A.CypherValue>>:
  match rows:
    case Nil{}:
      List.reverse(&2, List<&2, A.CypherValue>, acc)
    case row <> rest:
      tck_rows_values_go(rest, P.projected_row_values(row) <> acc)

def tck_rows_values(
  rows: List<&2, P.CypherProjectedRow>
) -> List<&2, List<&2, A.CypherValue>>:
  tck_rows_values_go(rows, Nil{})

def tck_labels_subset(
  expected: List<&2, String>,
  +actual: List<&2, String>
) -> Bool:
  match expected:
    case Nil{}:
      True{}
    case label <> rest:
      Bool.and(
        List.contains(~String, ~String.eq, actual, label),
        tck_labels_subset(rest, actual)
      )

def tck_expected_node_eq(
  expected: A.CypherNodeValue,
  actual: A.CypherNodeValue
) -> Bool:
  match expected actual:
    case A.cypher_node_value{_, +expected_labels, expected_properties} A.cypher_node_value{_, +actual_labels, actual_properties}:
      Bool.and(
        U32.is_eq(
          R.runtime_list_length(String, expected_labels),
          R.runtime_list_length(String, actual_labels)
        ),
        Bool.and(
          tck_labels_subset(expected_labels, actual_labels),
          R.value_eq(
            A.cypher_map{expected_properties},
            A.cypher_map{actual_properties}
          )
        )
      )

def tck_expected_relationship_eq(
  expected: A.CypherRelationshipValue,
  actual: A.CypherRelationshipValue
) -> Bool:
  match expected actual:
    case A.cypher_relationship_value{_, expected_kind, _, _, expected_properties} A.cypher_relationship_value{_, actual_kind, _, _, actual_properties}:
      Bool.and(
        String.eq(expected_kind, actual_kind),
        R.value_eq(
          A.cypher_map{expected_properties},
          A.cypher_map{actual_properties}
        )
      )

# tck_eq_value: a whole value; tck_eq_rest: the rest of a list or path whose
# earlier items compared `ok`, or the rest of a map's entries (the entry counts
# already compared equal), each earlier entry `ok`
type CypherTckEqMode is Data:
  tck_eq_value{}
  tck_eq_rest{ok: Bool}

def tck_eq_done(mode: CypherTckEqMode) -> Bool:
  match mode:
    case tck_eq_value{}:
      True{}
    case tck_eq_rest{ok}:
      ok

def tck_map_size(value: A.CypherValue) -> U32:
  match value:
    case A.cypher_map{entries}:
      R.runtime_list_length(A.CypherMapEntry, entries)
    case _:
      0

# A structural recursion on the expected (left) value: lists and paths item by
# item, maps entry by entry (every expected entry is in the actual map, with an
# equal value, and the maps have as many entries); the walk on a rest is a tail
# call that carries whether all so far were equal.
def tck_equal_go(
  +left: A.CypherValue,
  +right: A.CypherValue,
  mode: CypherTckEqMode
) -> Bool:
  match left right:
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}}:
      tck_eq_done(mode)
    case A.cypher_list{a <> as} A.cypher_list{b <> bs}:
      match mode:
        case tck_eq_value{}:
          tck_equal_go(A.cypher_list{as}, A.cypher_list{bs}, tck_eq_rest{tck_equal_go(a, b, tck_eq_value{})})
        case tck_eq_rest{ok}:
          match ok:
            case True{}:
              tck_equal_go(A.cypher_list{as}, A.cypher_list{bs}, tck_eq_rest{tck_equal_go(a, b, tck_eq_value{})})
            case False{}:
              False{}
    case A.cypher_list{_} A.cypher_list{_}:
      False{}
    case A.cypher_path{Nil{}} A.cypher_path{Nil{}}:
      tck_eq_done(mode)
    case A.cypher_path{a <> as} A.cypher_path{b <> bs}:
      match mode:
        case tck_eq_value{}:
          tck_equal_go(A.cypher_path{as}, A.cypher_path{bs}, tck_eq_rest{tck_equal_go(a, b, tck_eq_value{})})
        case tck_eq_rest{ok}:
          match ok:
            case True{}:
              tck_equal_go(A.cypher_path{as}, A.cypher_path{bs}, tck_eq_rest{tck_equal_go(a, b, tck_eq_value{})})
            case False{}:
              False{}
    case A.cypher_path{_} A.cypher_path{_}:
      False{}
    case A.cypher_node{expected} A.cypher_node{actual}:
      tck_expected_node_eq(expected, actual)
    case A.cypher_relationship{expected} A.cypher_relationship{actual}:
      tck_expected_relationship_eq(expected, actual)
    case A.cypher_map{Nil{}} A.cypher_map{_}:
      match mode:
        case tck_eq_value{}:
          U32.is_eq(tck_map_size(left), tck_map_size(right))
        case tck_eq_rest{ok}:
          ok
    case A.cypher_map{A.cypher_map_entry{+key, value} <> rest} A.cypher_map{+b}:
      match mode:
        case tck_eq_value{}:
          Bool.and(
            U32.is_eq(tck_map_size(left), tck_map_size(right)),
            tck_equal_go(
              A.cypher_map{rest},
              A.cypher_map{b},
              tck_eq_rest{R.runtime_maybe_fold(A.CypherValue, Bool, R.map_get(key, b), False{}, actual => tck_equal_go(value, actual, tck_eq_value{}))}
            )
          )
        case tck_eq_rest{ok}:
          match ok:
            case True{}:
              tck_equal_go(
                A.cypher_map{rest},
                A.cypher_map{b},
                tck_eq_rest{R.runtime_maybe_fold(A.CypherValue, Bool, R.map_get(key, b), False{}, actual => tck_equal_go(value, actual, tck_eq_value{}))}
              )
            case False{}:
              False{}
    case _ _:
      R.value_eq(left, right)

def tck_values_equal(
  left: List<&2, A.CypherValue>,
  right: List<&2, A.CypherValue>
) -> Bool:
  tck_equal_go(A.cypher_list{left}, A.cypher_list{right}, tck_eq_value{})

def tck_rows_in_order_go(
  actual: List<&2, List<&2, A.CypherValue>>,
  expected: List<&2, List<&2, A.CypherValue>>
) -> Bool:
  match actual expected:
    case Nil{} Nil{}:
      True{}
    case a <> as e <> es:
      Bool.and(
        tck_values_equal(a, e),
        tck_rows_in_order_go(as, es)
      )
    case _ _:
      False{}

def tck_rows_in_order(
  actual: List<&2, List<&2, A.CypherValue>>,
  expected: List<&2, List<&2, A.CypherValue>>
) -> Bool:
  tck_rows_in_order_go(actual, expected)

def tck_drop_first(A: Data, xs: List<&2, A>) -> List<&2, A>:
  match xs:
    case Nil{}:
      Nil{}
    case _ <> rest:
      rest

# expected without the first row `equal` to row (None if there is none), the
# rows before it kept in reverse order before the rest. `hit`: whether the row
# last moved to `skipped` (its head) is the one.
def tck_any_order_remove(
  ~equal: List<&2, A.CypherValue> -> List<&2, A.CypherValue> -> Bool,
  expected: List<&2, List<&2, A.CypherValue>>,
  +row: List<&2, A.CypherValue>,
  +skipped: List<&2, List<&2, A.CypherValue>>,
  hit: Bool
) -> Maybe<&2, List<&2, List<&2, A.CypherValue>>>:
  match expected:
    case Nil{}:
      match hit:
        case True{}:
          Some{tck_drop_first(List<&2, A.CypherValue>, skipped)}
        case False{}:
          None{}
    case +candidate <> rest:
      match hit:
        case True{}:
          Some{List.append(&2, List<&2, A.CypherValue>, tck_drop_first(List<&2, A.CypherValue>, skipped), candidate <> rest)}
        case False{}:
          tck_any_order_remove(~equal, rest, row, candidate <> skipped, equal(row, candidate))

# the rows are the expected ones in some order, rows compared by `equal`: each
# actual row removes an equal expected row (None once one has none)
def tck_any_order_go(
  ~equal: List<&2, A.CypherValue> -> List<&2, A.CypherValue> -> Bool,
  actual: List<&2, List<&2, A.CypherValue>>,
  remaining: Maybe<&2, List<&2, List<&2, A.CypherValue>>>
) -> Bool:
  match actual:
    case Nil{}:
      match remaining:
        case Some{Nil{}}:
          True{}
        case _:
          False{}
    case row <> rest:
      match remaining:
        case None{}:
          False{}
        case Some{expected}:
          tck_any_order_go(~equal, rest, tck_any_order_remove(~equal, expected, row, Nil{}, False{}))

def tck_rows_any_order(
  actual: List<&2, List<&2, A.CypherValue>>,
  expected: List<&2, List<&2, A.CypherValue>>
) -> Bool:
  tck_any_order_go(~(a => b => tck_values_equal(a, b)), actual, Some{expected})

# unordered_eq_value: two whole values; unordered_eq_scan: the left value is a
# list item <> rest, the right one the candidates for item not tried yet,
# `skipped` the ones tried (last first), `hit` whether the last tried one
# (skipped's head) equals item
type CypherUnorderedEqMode is Data:
  unordered_eq_value{}
  unordered_eq_scan{skipped: List<&2, A.CypherValue>, hit: Bool}

# Lists compare as multisets of their items (to any depth); other values as
# tck_equal_go. A structural recursion on the left value: an item is looked
# for among the right list's items (left unchanged, the candidates shrink),
# then the left list's rest is compared with the right items left over.
def tck_unordered_equal_go(
  +left: A.CypherValue,
  right: A.CypherValue,
  mode: CypherUnorderedEqMode
) -> Bool:
  match left right:
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}}:
      True{}
    case A.cypher_list{Nil{}} A.cypher_list{_}:
      False{}
    case A.cypher_list{+item <> rest} A.cypher_list{Nil{}}:
      match mode:
        case unordered_eq_value{}:
          False{}
        case unordered_eq_scan{skipped, hit}:
          match hit:
            case True{}:
              tck_unordered_equal_go(A.cypher_list{rest}, A.cypher_list{tck_drop_first(A.CypherValue, skipped)}, unordered_eq_value{})
            case False{}:
              False{}
    case A.cypher_list{+item <> rest} A.cypher_list{+candidate <> candidates}:
      match mode:
        case unordered_eq_value{}:
          tck_unordered_equal_go(left, A.cypher_list{candidates}, unordered_eq_scan{[candidate], tck_unordered_equal_go(item, candidate, unordered_eq_value{})})
        case unordered_eq_scan{skipped, hit}:
          match hit:
            case True{}:
              tck_unordered_equal_go(
                A.cypher_list{rest},
                A.cypher_list{List.append(&2, A.CypherValue, tck_drop_first(A.CypherValue, skipped), candidate <> candidates)},
                unordered_eq_value{}
              )
            case False{}:
              tck_unordered_equal_go(left, A.cypher_list{candidates}, unordered_eq_scan{candidate <> skipped, tck_unordered_equal_go(item, candidate, unordered_eq_value{})})
    case _ _:
      tck_equal_go(left, right, tck_eq_value{})

def tck_values_equal_unordered(
  left: List<&2, A.CypherValue>,
  right: List<&2, A.CypherValue>
) -> Bool:
  tck_unordered_equal_go(A.cypher_list{left}, A.cypher_list{right}, unordered_eq_value{})

def tck_rows_empty(rows: List<&2, P.CypherProjectedRow>) -> Bool:
  match rows:
    case Nil{}:
      True{}
    case _:
      False{}

def tck_result_is_empty(result: Q.CypherQueryResult) -> Bool:
  tck_rows_empty(tck_result_rows(result))

# TCK result tables name their columns: a result with the same named values in
# a different column order is the same result. Reorder each expected row into
# the result's column order before comparing rows.
def tck_column_index(+name: String, +columns: List<&2, String>, +index: U32) -> Maybe<&2, U32>:
  match columns:
    case Nil{}:
      None{}
    case column <> rest:
      Bool.pick(
        Maybe<&2, U32>,
        String.eq(name, column),
        Some{index},
        tck_column_index(name, rest, U32.add(index, 1))
      )

def tck_reorder_row(
  +actual_columns: List<&2, String>,
  +expected_columns: List<&2, String>,
  +expected_values: List<&2, A.CypherValue>,
  +fallback: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match actual_columns:
    case Nil{}:
      Nil{}
    case name <> rest:
      R.runtime_maybe_fold(
        U32,
        List<&2, A.CypherValue>,
        tck_column_index(name, expected_columns, 0),
        fallback,
        index =>
          R.runtime_maybe_fold(
            A.CypherValue,
            List<&2, A.CypherValue>,
            R.index_get(A.cypher_list{expected_values}, index),
            fallback,
            value => value <> tck_reorder_row(rest, expected_columns, expected_values, fallback)
          )
      )

def tck_reorder_rows(
  +actual_columns: List<&2, String>,
  +expected_columns: List<&2, String>,
  rows: List<&2, List<&2, A.CypherValue>>
) -> List<&2, List<&2, A.CypherValue>>:
  match rows:
    case Nil{}:
      Nil{}
    case +row <> rest:
      tck_reorder_row(actual_columns, expected_columns, row, row) <> tck_reorder_rows(actual_columns, expected_columns, rest)

def tck_columns_present(
  +actual: List<&2, String>,
  +expected: List<&2, String>
) -> Bool:
  match actual:
    case Nil{}:
      True{}
    case name <> rest:
      Bool.and(List.contains(~String, ~String.eq, expected, name), tck_columns_present(rest, expected))

def tck_columns_match(
  +actual: List<&2, String>,
  +expected: List<&2, String>
) -> Bool:
  Bool.and(
    U32.is_eq(R.runtime_list_length(String, actual), R.runtime_list_length(String, expected)),
    tck_columns_present(actual, expected)
  )

# a match, not a Bool.pick: compiled code would run both comparisons
def tck_rows_compare(in_order: Bool, +rows: List<&2, List<&2, A.CypherValue>>, +aligned: List<&2, List<&2, A.CypherValue>>) -> Bool:
  match in_order:
    case True{}:
      tck_rows_in_order(rows, aligned)
    case False{}:
      tck_rows_any_order(rows, aligned)

def tck_result_matches(
  +result: Q.CypherQueryResult,
  +expected_columns: List<&2, String>,
  +expected_rows: List<&2, List<&2, A.CypherValue>>,
  in_order: Bool
) -> Bool:
  +columns = tck_result_columns(result)
  +rows = tck_rows_values(tck_result_rows(result))
  +aligned = tck_reorder_rows(columns, expected_columns, expected_rows)
  Bool.and(
    tck_columns_match(columns, expected_columns),
    tck_rows_compare(in_order, rows, aligned)
  )

def tck_rows_in_order_unordered_go(
  actual: List<&2, List<&2, A.CypherValue>>,
  expected: List<&2, List<&2, A.CypherValue>>
) -> Bool:
  match actual expected:
    case Nil{} Nil{}:
      True{}
    case a <> as e <> es:
      Bool.and(
        tck_values_equal_unordered(a, e),
        tck_rows_in_order_unordered_go(as, es)
      )
    case _ _:
      False{}

def tck_rows_compare_unordered(in_order: Bool, +rows: List<&2, List<&2, A.CypherValue>>, +aligned: List<&2, List<&2, A.CypherValue>>) -> Bool:
  match in_order:
    case True{}:
      tck_rows_in_order_unordered_go(rows, aligned)
    case False{}:
      tck_any_order_go(~(a => b => tck_values_equal_unordered(a, b)), rows, Some{aligned})

def tck_result_matches_unordered_lists(
  +result: Q.CypherQueryResult,
  +expected_columns: List<&2, String>,
  +expected_rows: List<&2, List<&2, A.CypherValue>>,
  in_order: Bool
) -> Bool:
  +columns = tck_result_columns(result)
  +rows = tck_rows_values(tck_result_rows(result))
  +aligned = tck_reorder_rows(columns, expected_columns, expected_rows)
  Bool.and(
    tck_columns_match(columns, expected_columns),
    tck_rows_compare_unordered(in_order, rows, aligned)
  )

def tck_label_member(label: String, labels: List<&2, String>) -> Bool:
  List.contains(~String, ~String.eq, labels, label)

# the labels of the nodes, each once (last seen first): a walk on the nodes,
# and on the labels of the node at their head
def tck_collect_labels_go(
  nodes: List<&2, A.CypherNodeValue>,
  labels: List<&2, String>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match nodes:
    case Nil{}:
      match labels:
        case Nil{}:
          acc
        case +label <> rest:
          tck_collect_labels_go(Nil{}, rest, Bool.pick(List<&2, String>, tck_label_member(label, acc), acc, label <> acc))
    case A.cypher_node_value{id, next_labels, properties} <> more:
      match labels:
        case Nil{}:
          tck_collect_labels_go(more, next_labels, acc)
        case +label <> rest:
          tck_collect_labels_go(A.cypher_node_value{id, next_labels, properties} <> more, rest, Bool.pick(List<&2, String>, tck_label_member(label, acc), acc, label <> acc))

def tck_node_eq(left: A.CypherNodeValue, right: A.CypherNodeValue) -> Bool:
  match left right:
    case A.cypher_node_value{left_id, left_labels, left_properties} A.cypher_node_value{right_id, right_labels, right_properties}:
      Bool.and(
        String.eq(left_id, right_id),
        Bool.and(
          R.runtime_list_eq(String, String.eq, left_labels, right_labels),
          R.value_eq(A.cypher_map{left_properties}, A.cypher_map{right_properties})
        )
      )

def tck_relationship_eq(
  left: A.CypherRelationshipValue,
  right: A.CypherRelationshipValue
) -> Bool:
  match left right:
    case A.cypher_relationship_value{left_id, left_kind, left_start, left_end, left_properties} A.cypher_relationship_value{right_id, right_kind, right_start, right_end, right_properties}:
      Bool.and(
        String.eq(left_id, right_id),
        Bool.and(
          String.eq(left_kind, right_kind),
          Bool.and(
            String.eq(left_start, right_start),
            Bool.and(
              String.eq(left_end, right_end),
              R.value_eq(A.cypher_map{left_properties}, A.cypher_map{right_properties})
            )
          )
        )
      )

def tck_database_equal(before: R.CypherDatabase, after: R.CypherDatabase) -> Bool:
  match before after:
    case R.cypher_database{before_nodes, before_relationships} R.cypher_database{after_nodes, after_relationships}:
      Bool.and(
        R.runtime_list_eq(A.CypherNodeValue, tck_node_eq, before_nodes, after_nodes),
        R.runtime_list_eq(A.CypherRelationshipValue, tck_relationship_eq, before_relationships, after_relationships)
      )

type CypherEntityFact is Data:
  cypher_entity_fact{kind: String, id: String}

def tck_node_entities_go(
  nodes: List<&2, A.CypherNodeValue>,
  +acc: List<&2, CypherEntityFact>
) -> List<&2, CypherEntityFact>:
  match nodes:
    case Nil{}:
      acc
    case A.cypher_node_value{id, _, _} <> rest:
      tck_node_entities_go(rest, cypher_entity_fact{"node", id} <> acc)

def tck_relationship_entities_go(
  relationships: List<&2, A.CypherRelationshipValue>,
  +acc: List<&2, CypherEntityFact>
) -> List<&2, CypherEntityFact>:
  match relationships:
    case Nil{}:
      acc
    case A.cypher_relationship_value{id, _, _, _, _} <> rest:
      tck_relationship_entities_go(rest, cypher_entity_fact{"relationship", id} <> acc)

def tck_node_entities(db: R.CypherDatabase) -> List<&2, CypherEntityFact>:
  match db:
    case R.cypher_database{nodes, _}:
      tck_node_entities_go(nodes, Nil{})

def tck_relationship_entities(db: R.CypherDatabase) -> List<&2, CypherEntityFact>:
  match db:
    case R.cypher_database{_, relationships}:
      tck_relationship_entities_go(relationships, Nil{})

def tck_entity_fact_eq(left: CypherEntityFact, right: CypherEntityFact) -> Bool:
  match left right:
    case cypher_entity_fact{left_kind, left_id} cypher_entity_fact{right_kind, right_id}:
      Bool.and(String.eq(left_kind, right_kind), String.eq(left_id, right_id))

def tck_entity_fact_member(
  +fact: CypherEntityFact,
  facts: List<&2, CypherEntityFact>
) -> Bool:
  match facts:
    case Nil{}:
      False{}
    case candidate <> rest:
      Bool.pick(
        Bool,
        tck_entity_fact_eq(fact, candidate),
        True{},
        tck_entity_fact_member(fact, rest)
      )

# how many of xs are not in ys
def tck_count_missing(
  ~F: Data,
  ~member: F -> List<&2, F> -> Bool,
  xs: List<&2, F>,
  +ys: List<&2, F>,
  +acc: U32
) -> U32:
  match xs:
    case Nil{}:
      acc
    case x <> rest:
      tck_count_missing(~F, ~member, rest, ys, Bool.pick(U32, member(x, ys), acc, U32.add(acc, 1)))

type CypherPropertyFact is Data:
  cypher_property_fact{kind: String, id: String, key: String, value: A.CypherValue}

def tck_entry_facts_go(
  +kind: String,
  +id: String,
  entries: List<&2, A.CypherMapEntry>,
  +acc: List<&2, CypherPropertyFact>
) -> List<&2, CypherPropertyFact>:
  match entries:
    case Nil{}:
      acc
    case A.cypher_map_entry{key, value} <> rest:
      tck_entry_facts_go(kind, id, rest, cypher_property_fact{kind, id, key, value} <> acc)

def tck_node_facts_go(
  nodes: List<&2, A.CypherNodeValue>,
  +acc: List<&2, CypherPropertyFact>
) -> List<&2, CypherPropertyFact>:
  match nodes:
    case Nil{}:
      acc
    case A.cypher_node_value{id, _, properties} <> rest:
      tck_node_facts_go(rest, tck_entry_facts_go("node", id, properties, acc))

def tck_relationship_facts_go(
  relationships: List<&2, A.CypherRelationshipValue>,
  +acc: List<&2, CypherPropertyFact>
) -> List<&2, CypherPropertyFact>:
  match relationships:
    case Nil{}:
      acc
    case A.cypher_relationship_value{id, _, _, _, properties} <> rest:
      tck_relationship_facts_go(rest, tck_entry_facts_go("relationship", id, properties, acc))

def tck_property_facts(db: R.CypherDatabase) -> List<&2, CypherPropertyFact>:
  match db:
    case R.cypher_database{nodes, relationships}:
      tck_relationship_facts_go(relationships, tck_node_facts_go(nodes, Nil{}))

def tck_fact_eq(left: CypherPropertyFact, right: CypherPropertyFact) -> Bool:
  match left right:
    case cypher_property_fact{left_kind, left_id, left_key, left_value} cypher_property_fact{right_kind, right_id, right_key, right_value}:
      Bool.and(
        String.eq(left_kind, right_kind),
        Bool.and(
          String.eq(left_id, right_id),
          Bool.and(
            String.eq(left_key, right_key),
            R.value_eq(left_value, right_value)
          )
        )
      )

def tck_fact_member(
  +fact: CypherPropertyFact,
  facts: List<&2, CypherPropertyFact>
) -> Bool:
  match facts:
    case Nil{}:
      False{}
    case candidate <> rest:
      Bool.pick(Bool, tck_fact_eq(fact, candidate), True{}, tck_fact_member(fact, rest))

def tck_labels(db: R.CypherDatabase) -> List<&2, String>:
  match db:
    case R.cypher_database{nodes, _}:
      tck_collect_labels_go(nodes, Nil{}, Nil{})

def tck_count_label_additions(
  after: List<&2, String>,
  +before: List<&2, String>,
  +acc: U32
) -> U32:
  match after:
    case Nil{}:
      acc
    case label <> rest:
      +next_acc = Bool.pick(
        U32,
        List.contains(~String, ~String.eq, before, label),
        acc,
        U32.add(acc, 1)
      )
      tck_count_label_additions(rest, before, next_acc)

def tck_count_label_removals(
  before: List<&2, String>,
  +after: List<&2, String>,
  +acc: U32
) -> U32:
  match before:
    case Nil{}:
      acc
    case label <> rest:
      +next_acc = Bool.pick(
        U32,
        List.contains(~String, ~String.eq, after, label),
        acc,
        U32.add(acc, 1)
      )
      tck_count_label_removals(rest, after, next_acc)

def tck_side_effects(
  +before: R.CypherDatabase,
  +after: R.CypherDatabase,
  add_nodes: U32,
  remove_nodes: U32,
  add_relationships: U32,
  remove_relationships: U32,
  add_properties: U32,
  remove_properties: U32,
  add_labels: U32,
  remove_labels: U32
) -> Bool:
  Bool.and(
    U32.is_eq(
      tck_count_missing(~CypherEntityFact, ~(f => fs => tck_entity_fact_member(f, fs)), tck_node_entities(after), tck_node_entities(before), 0),
      add_nodes
    ),
    Bool.and(
      U32.is_eq(
        tck_count_missing(~CypherEntityFact, ~(f => fs => tck_entity_fact_member(f, fs)), tck_node_entities(before), tck_node_entities(after), 0),
        remove_nodes
      ),
      Bool.and(
        U32.is_eq(
          tck_count_missing(~CypherEntityFact, ~(f => fs => tck_entity_fact_member(f, fs)),
            tck_relationship_entities(after),
            tck_relationship_entities(before),
            0
          ),
          add_relationships
        ),
        Bool.and(
          U32.is_eq(
            tck_count_missing(~CypherEntityFact, ~(f => fs => tck_entity_fact_member(f, fs)),
              tck_relationship_entities(before),
              tck_relationship_entities(after),
              0
            ),
            remove_relationships
          ),
          Bool.and(
            U32.is_eq(
              tck_count_missing(~CypherPropertyFact, ~(f => fs => tck_fact_member(f, fs)), tck_property_facts(after), tck_property_facts(before), 0),
              add_properties
            ),
            Bool.and(
              U32.is_eq(
                tck_count_missing(~CypherPropertyFact, ~(f => fs => tck_fact_member(f, fs)), tck_property_facts(before), tck_property_facts(after), 0),
                remove_properties
              ),
              Bool.and(
                U32.is_eq(
                  tck_count_label_additions(tck_labels(after), tck_labels(before), 0),
                  add_labels
                ),
                U32.is_eq(
                  tck_count_label_removals(tck_labels(before), tck_labels(after), 0),
                  remove_labels
                )
              )
            )
          )
        )
      )
    )
  )

def tck_error_category(error: R.CypherRuntimeError) -> String:
  match error:
    case R.runtime_parse_error{_, _}:
      "SyntaxError"
    case R.runtime_missing_parameter{_}:
      "ParameterMissing"
    case R.runtime_type_error{_, _}:
      "TypeError"
    case R.runtime_non_boolean{_}:
      "TypeError"
    case R.runtime_invalid_index{}:
      "TypeError"
    case R.runtime_invalid_slice{_}:
      "TypeError"
    case R.runtime_division_by_zero{}:
      "ArithmeticError"
    case R.runtime_integer_overflow{}:
      "ArithmeticError"
    case R.runtime_missing_graph_entity{_, _}:
      "EntityNotFound"
    case R.runtime_function_arity{_, _, _}:
      "ArgumentError"
    case R.runtime_argument_error{_, _}:
      "ArgumentError"
    case R.runtime_unknown_function{_}:
      "SyntaxError"
    case R.runtime_invalid_aggregate{_}:
      "ArgumentError"
    case R.runtime_distinct_non_aggregate{_}:
      "ArgumentError"
    case R.runtime_procedure_error{_}:
      "ProcedureError"
    case R.runtime_incomparable_values{_, _}:
      "TypeError"
    case R.runtime_entity_in_use{_, _}:
      "ConstraintVerificationFailed"
    case R.runtime_unbound_variable{_}:
      "SyntaxError"
    case R.runtime_variable_bound{_}:
      "SyntaxError"
    case R.runtime_transaction_error{_}:
      "SemanticError"
    case R.runtime_fuel_exhausted{}:
      "SemanticError"
    case R.runtime_unsupported_expression{}:
      "SemanticError"
    case R.runtime_unsupported_pattern{}:
      "SemanticError"
    case R.runtime_star_projection{}:
      "SyntaxError"
    case R.runtime_semantic_error{category, _}:
      category

def tck_error_is(error: R.CypherRuntimeError, category: String) -> Bool:
  String.eq(tck_error_category(error), category)
