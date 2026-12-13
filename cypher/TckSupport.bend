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

def tck_row_values(row: P.CypherProjectedRow) -> List<&2, A.CypherValue>:
  match row:
    case P.cypher_projected_row{_, _, values}:
      values

def tck_rows_values_go(
  rows: List<&2, P.CypherProjectedRow>,
  +acc: List<&2, List<&2, A.CypherValue>>
) -> List<&2, List<&2, A.CypherValue>>:
  match rows:
    case Nil{}:
      List.reverse(&2, List<&2, A.CypherValue>, acc)
    case row <> rest:
      tck_rows_values_go(rest, tck_row_values(row) <> acc)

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

type CypherTckEqMode is Data:
  tck_eq_values{left: A.CypherValue, right: A.CypherValue}
  tck_eq_lists{left: List<&2, A.CypherValue>, right: List<&2, A.CypherValue>}
  tck_eq_maps{left: List<&2, A.CypherMapEntry>, right: List<&2, A.CypherMapEntry>}

def tck_equal_go(
  +fuel: Nat,
  mode: CypherTckEqMode
) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+next_fuel:
      match mode:
        case tck_eq_values{left, right}:
          match left right:
            case A.cypher_list{a} A.cypher_list{b}:
              tck_equal_go(next_fuel, tck_eq_lists{a, b})
            case A.cypher_node{expected} A.cypher_node{actual}:
              tck_expected_node_eq(expected, actual)
            case A.cypher_relationship{expected} A.cypher_relationship{actual}:
              tck_expected_relationship_eq(expected, actual)
            case A.cypher_path{a} A.cypher_path{b}:
              tck_equal_go(next_fuel, tck_eq_lists{a, b})
            case A.cypher_map{+a} A.cypher_map{+b}:
              Bool.and(
                U32.is_eq(R.runtime_list_length(A.CypherMapEntry, a), R.runtime_list_length(A.CypherMapEntry, b)),
                tck_equal_go(next_fuel, tck_eq_maps{a, b})
              )
            case _ _:
              R.value_eq(left, right)
        case tck_eq_lists{left, right}:
          match left right:
            case Nil{} Nil{}:
              True{}
            case a <> as b <> bs:
              Bool.and(
                tck_equal_go(next_fuel, tck_eq_values{a, b}),
                tck_equal_go(next_fuel, tck_eq_lists{as, bs})
              )
            case _ _:
              False{}
        # maps: every expected entry is in the actual map, with an equal value
        case tck_eq_maps{left, +right}:
          match left:
            case Nil{}:
              True{}
            case A.cypher_map_entry{+key, value} <> rest:
              Bool.and(
                R.runtime_maybe_fold(
                  A.CypherValue,
                  Bool,
                  R.map_get(key, right),
                  False{},
                  actual => tck_equal_go(next_fuel, tck_eq_values{value, actual})
                ),
                tck_equal_go(next_fuel, tck_eq_maps{rest, right})
              )

def tck_values_equal(
  left: List<&2, A.CypherValue>,
  right: List<&2, A.CypherValue>
) -> Bool:
  tck_equal_go(4096n, tck_eq_lists{left, right})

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

type CypherAnyOrderMode is Data:
  any_order_rows{actual: List<&2, List<&2, A.CypherValue>>, expected: List<&2, List<&2, A.CypherValue>>}
  any_order_remove{
    row: List<&2, A.CypherValue>,
    expected: List<&2, List<&2, A.CypherValue>>,
    actual: List<&2, List<&2, A.CypherValue>>,
    skipped: List<&2, List<&2, A.CypherValue>>,
  }

def tck_any_order_go(
  +fuel: Nat,
  mode: CypherAnyOrderMode
) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+next_fuel:
      match mode:
        case any_order_rows{actual, expected}:
          match actual expected:
            case Nil{} Nil{}:
              True{}
            case row <> rest _:
              tck_any_order_go(next_fuel, any_order_remove{row, expected, rest, Nil{}})
            case _ _:
              False{}
        case any_order_remove{+row, expected, +actual, +skipped}:
          match expected:
            case Nil{}:
              False{}
            case +candidate <> +rest:
              # the pick chooses the next mode (data), so only one search goes on:
              # compiled code evaluates both arguments of a Bool.pick
              tck_any_order_go(
                next_fuel,
                Bool.pick(
                  CypherAnyOrderMode,
                  tck_values_equal(row, candidate),
                  any_order_rows{actual, List.append(&2, List<&2, A.CypherValue>, skipped, rest)},
                  any_order_remove{row, rest, actual, candidate <> skipped}
                )
              )

def tck_rows_any_order(
  actual: List<&2, List<&2, A.CypherValue>>,
  expected: List<&2, List<&2, A.CypherValue>>
) -> Bool:
  tck_any_order_go(4096n, any_order_rows{actual, expected})

type CypherUnorderedEqMode is Data:
  unordered_eq_values{left: A.CypherValue, right: A.CypherValue}
  unordered_eq_lists{left: List<&2, A.CypherValue>, right: List<&2, A.CypherValue>}
  unordered_eq_remove{
    item: A.CypherValue,
    right: List<&2, A.CypherValue>,
    left: List<&2, A.CypherValue>,
    skipped: List<&2, A.CypherValue>,
  }

def tck_unordered_equal_go(
  +fuel: Nat,
  mode: CypherUnorderedEqMode
) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+next_fuel:
      match mode:
        case unordered_eq_values{left, right}:
          match left right:
            case A.cypher_list{a} A.cypher_list{b}:
              tck_unordered_equal_go(next_fuel, unordered_eq_lists{a, b})
            case _ _:
              tck_equal_go(next_fuel, tck_eq_values{left, right})
        case unordered_eq_lists{left, right}:
          match left right:
            case Nil{} Nil{}:
              True{}
            case item <> rest _:
              tck_unordered_equal_go(next_fuel, unordered_eq_remove{item, right, rest, Nil{}})
            case _ _:
              False{}
        case unordered_eq_remove{+item, right, +left, +skipped}:
          match right:
            case Nil{}:
              False{}
            case +candidate <> +rest:
              tck_unordered_equal_go(
                next_fuel,
                Bool.pick(
                  CypherUnorderedEqMode,
                  tck_unordered_equal_go(next_fuel, unordered_eq_values{item, candidate}),
                  unordered_eq_lists{left, List.append(&2, A.CypherValue, skipped, rest)},
                  unordered_eq_remove{item, rest, left, candidate <> skipped}
                )
              )

def tck_values_equal_unordered(
  left: List<&2, A.CypherValue>,
  right: List<&2, A.CypherValue>
) -> Bool:
  tck_unordered_equal_go(4096n, unordered_eq_lists{left, right})

type CypherUnorderedRowsMode is Data:
  unordered_rows{actual: List<&2, List<&2, A.CypherValue>>, expected: List<&2, List<&2, A.CypherValue>>}
  unordered_rows_remove{
    row: List<&2, A.CypherValue>,
    expected: List<&2, List<&2, A.CypherValue>>,
    actual: List<&2, List<&2, A.CypherValue>>,
    skipped: List<&2, List<&2, A.CypherValue>>,
  }

def tck_unordered_rows_go(
  +fuel: Nat,
  mode: CypherUnorderedRowsMode
) -> Bool:
  match fuel:
    case 0n:
      False{}
    case 1n+next_fuel:
      match mode:
        case unordered_rows{actual, expected}:
          match actual expected:
            case Nil{} Nil{}:
              True{}
            case row <> rest _:
              tck_unordered_rows_go(next_fuel, unordered_rows_remove{row, expected, rest, Nil{}})
            case _ _:
              False{}
        case unordered_rows_remove{+row, expected, +actual, +skipped}:
          match expected:
            case Nil{}:
              False{}
            case +candidate <> +rest:
              tck_unordered_rows_go(
                next_fuel,
                Bool.pick(
                  CypherUnorderedRowsMode,
                  tck_values_equal_unordered(row, candidate),
                  unordered_rows{actual, List.append(&2, List<&2, A.CypherValue>, skipped, rest)},
                  unordered_rows_remove{row, rest, actual, candidate <> skipped}
                )
              )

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
      tck_unordered_rows_go(4096n, unordered_rows{rows, aligned})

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

def tck_collect_labels_go(
  +fuel: Nat,
  +labels: List<&2, String>,
  +nodes: List<&2, A.CypherNodeValue>,
  +acc: List<&2, String>
) -> List<&2, String>:
  match fuel:
    case 0n:
      acc
    case 1n+next_fuel:
      match labels:
        case Nil{}:
          match nodes:
            case Nil{}:
              acc
            case A.cypher_node_value{_, next_labels, _} <> rest:
              tck_collect_labels_go(next_fuel, next_labels, rest, acc)
        case +label <> rest:
          +next_acc = Bool.pick(
            List<&2, String>,
            tck_label_member(label, acc),
            acc,
            label <> acc
          )
          tck_collect_labels_go(next_fuel, rest, nodes, next_acc)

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

def tck_count_delta(+before: U32, +after: U32, +add: U32, +remove: U32) -> Bool:
  match add remove:
    case 0 0:
      U32.is_eq(before, after)
    case _ 0:
      Bool.and(U32.is_ge(after, before), U32.is_eq(U32.sub(after, before), add))
    case 0 _:
      Bool.and(U32.is_ge(before, after), U32.is_eq(U32.sub(before, after), remove))
    case _ _:
      False{}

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

def tck_count_entity_additions(
  after: List<&2, CypherEntityFact>,
  +before: List<&2, CypherEntityFact>,
  +acc: U32
) -> U32:
  match after:
    case Nil{}:
      acc
    case fact <> rest:
      +next_acc = Bool.pick(
        U32,
        tck_entity_fact_member(fact, before),
        acc,
        U32.add(acc, 1)
      )
      tck_count_entity_additions(rest, before, next_acc)

def tck_count_entity_removals(
  before: List<&2, CypherEntityFact>,
  +after: List<&2, CypherEntityFact>,
  +acc: U32
) -> U32:
  match before:
    case Nil{}:
      acc
    case fact <> rest:
      +next_acc = Bool.pick(
        U32,
        tck_entity_fact_member(fact, after),
        acc,
        U32.add(acc, 1)
      )
      tck_count_entity_removals(rest, after, next_acc)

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

def tck_count_fact_additions(
  after: List<&2, CypherPropertyFact>,
  +before: List<&2, CypherPropertyFact>,
  +acc: U32
) -> U32:
  match after:
    case Nil{}:
      acc
    case fact <> rest:
      +next_acc = Bool.pick(
        U32,
        tck_fact_member(fact, before),
        acc,
        U32.add(acc, 1)
      )
      tck_count_fact_additions(rest, before, next_acc)

def tck_count_fact_removals(
  before: List<&2, CypherPropertyFact>,
  +after: List<&2, CypherPropertyFact>,
  +acc: U32
) -> U32:
  match before:
    case Nil{}:
      acc
    case fact <> rest:
      +next_acc = Bool.pick(
        U32,
        tck_fact_member(fact, after),
        acc,
        U32.add(acc, 1)
      )
      tck_count_fact_removals(rest, after, next_acc)

def tck_labels(db: R.CypherDatabase) -> List<&2, String>:
  match db:
    case R.cypher_database{nodes, _}:
      tck_collect_labels_go(4096n, Nil{}, nodes, Nil{})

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
      tck_count_entity_additions(tck_node_entities(after), tck_node_entities(before), 0),
      add_nodes
    ),
    Bool.and(
      U32.is_eq(
        tck_count_entity_removals(tck_node_entities(before), tck_node_entities(after), 0),
        remove_nodes
      ),
      Bool.and(
        U32.is_eq(
          tck_count_entity_additions(
            tck_relationship_entities(after),
            tck_relationship_entities(before),
            0
          ),
          add_relationships
        ),
        Bool.and(
          U32.is_eq(
            tck_count_entity_removals(
              tck_relationship_entities(before),
              tck_relationship_entities(after),
              0
            ),
            remove_relationships
          ),
          Bool.and(
            U32.is_eq(
              tck_count_fact_additions(tck_property_facts(after), tck_property_facts(before), 0),
              add_properties
            ),
            Bool.and(
              U32.is_eq(
                tck_count_fact_removals(tck_property_facts(before), tck_property_facts(after), 0),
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

def tck_eval_is_error(
  A: Data,
  result: R.CypherEval<A>
) -> Bool:
  match result:
    case R.eval_error{_}:
      True{}
    case R.eval_ok{_}:
      False{}

# --- Laws --------------------------------------------------------------------

law tck_any_order_ignores_row_order:
  {tck_rows_any_order(
    [[A.cypher_integer{2}], [A.cypher_integer{1}]],
    [[A.cypher_integer{1}], [A.cypher_integer{2}]]
  ) == True{} : Bool}

def tck_any_order_ignores_row_order():
  {==}

law tck_any_order_preserves_duplicates:
  {tck_rows_any_order(
    [[A.cypher_integer{1}], [A.cypher_integer{1}]],
    [[A.cypher_integer{1}], [A.cypher_integer{2}]]
  ) == False{} : Bool}

def tck_any_order_preserves_duplicates():
  {==}

law tck_unordered_list_comparison:
  {Bool.and(
    tck_values_equal_unordered(
      [A.cypher_integer{1}, A.cypher_integer{2}],
      [A.cypher_integer{2}, A.cypher_integer{1}]
    ),
    Bool.not(tck_values_equal_unordered(
      [A.cypher_integer{1}, A.cypher_integer{1}],
      [A.cypher_integer{1}, A.cypher_integer{2}]
    ))
  ) == True{} : Bool}

def tck_unordered_list_comparison():
  {==}

law tck_side_effect_zero_is_identity:
  {tck_side_effects(
    R.empty_database(),
    R.empty_database(),
    0,
    0,
    0,
    0,
    0,
    0,
    0,
    0
  ) == True{} : Bool}

def tck_side_effect_zero_is_identity():
  {==}

law tck_zero_delta_rejects_changes:
  {tck_count_delta(1, 2, 0, 0) == False{} : Bool}

def tck_zero_delta_rejects_changes():
  {==}

law tck_property_replacement_is_add_and_remove:
  {tck_side_effects(
    R.cypher_database{
      [A.cypher_node_value{"a", Nil{}, [A.cypher_map_entry{"x", A.cypher_integer{1}}]}],
      Nil{},
    },
    R.cypher_database{
      [A.cypher_node_value{"a", Nil{}, [A.cypher_map_entry{"x", A.cypher_integer{2}}]}],
      Nil{},
    },
    0,
    0,
    0,
    0,
    1,
    1,
    0,
    0
  ) == True{} : Bool}

def tck_property_replacement_is_add_and_remove():
  {==}

law tck_entity_replacement_is_add_and_remove:
  {tck_side_effects(
    R.cypher_database{[A.cypher_node_value{"a", Nil{}, Nil{}}], Nil{}},
    R.cypher_database{[A.cypher_node_value{"b", Nil{}, Nil{}}], Nil{}},
    1,
    1,
    0,
    0,
    0,
    0,
    0,
    0
  ) == True{} : Bool}

def tck_entity_replacement_is_add_and_remove():
  {==}

law tck_node_comparison_ignores_ids:
  {tck_values_equal(
    [A.cypher_node{A.cypher_node_value{"", ["Person"], Nil{}}}],
    [A.cypher_node{A.cypher_node_value{"n0", ["Person"], Nil{}}}]
  ) == True{} : Bool}

def tck_node_comparison_ignores_ids():
  {==}

law tck_relationship_comparison_ignores_ids:
  {tck_values_equal(
    [A.cypher_relationship{A.cypher_relationship_value{"", "R", "", "", Nil{}}}],
    [A.cypher_relationship{A.cypher_relationship_value{"r0", "R", "a", "b", Nil{}}}]
  ) == True{} : Bool}

def tck_relationship_comparison_ignores_ids():
  {==}

law tck_error_category_mapping:
  {Bool.and(
    tck_error_is(R.runtime_division_by_zero{}, "ArithmeticError"),
    tck_error_is(R.runtime_type_error{"integer", "string"}, "TypeError")
  ) == True{} : Bool}

def tck_error_category_mapping():
  {==}
