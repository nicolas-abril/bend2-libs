import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Show.bend as S
import ./Integer.bend as I
import ./Temporal.bend as T

# Deterministic total ordering for openCypher values.

type CypherCompareMode is Data:
  compare_values_mode{}
  compare_rank_after{order: Cmp}
  compare_classified_mode{ranked: CypherRankedValue}
  compare_lists_mode{left: List<&2, A.CypherValue>, right: List<&2, A.CypherValue>}
  compare_list_head_after{
    order: Cmp,
    left: List<&2, A.CypherValue>,
    right: List<&2, A.CypherValue>,
  }

def byte_values_go(
  bytes: List<&2, U32>,
  +acc: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match bytes:
    case Nil{}:
      List.reverse(&2, A.CypherValue, acc)
    case number <> rest:
      byte_values_go(rest, A.cypher_integer{number} <> acc)

def byte_values(bytes: List<&2, U32>) -> List<&2, A.CypherValue>:
  byte_values_go(bytes, Nil{})

# Cypher's orderability (the global sort order, ascending): map < node <
# relationship < list < path < point < datetime < local datetime < date <
# time < local time < duration < string < bytes < boolean < number < null
# (NaN, the greatest number, is placed among the numbers by f32_compare_nan)
def value_rank(value: A.CypherValue) -> U32:
  match value:
    case A.cypher_map{_}:
      0
    case A.cypher_node{_}:
      1
    case A.cypher_relationship{_}:
      2
    case A.cypher_list{_}:
      3
    case A.cypher_path{_}:
      4
    case A.cypher_point{_}:
      5
    case A.cypher_datetime{_, _, _, _}:
      6
    case A.cypher_local_datetime{_, _}:
      7
    case A.cypher_date{_}:
      8
    case A.cypher_time{_, _}:
      9
    case A.cypher_local_time{_}:
      10
    case A.cypher_duration{_}:
      11
    case A.cypher_string{_}:
      12
    case A.cypher_bytes{_}:
      13
    case A.cypher_bool{_}:
      14
    case A.cypher_integer{_}:
      15
    case A.cypher_negative_integer{_}:
      15
    case A.cypher_wide_integer{_, _, _}:
      15
    case A.cypher_float{_}:
      15
    case A.cypher_null{}:
      16

def u32_compare(+left: U32, +right: U32) -> Cmp:
  Bool.pick(
    Cmp,
    U32.is_lt(left, right),
    LT{},
    Bool.pick(Cmp, U32.is_gt(left, right), GT{}, EQ{})
  )

def f32_compare_nan(
  left_nan: Bool,
  +right_nan: Bool,
  +left: FL.F64,
  +right: FL.F64
) -> Cmp:
  match left_nan:
    case True{}:
      Bool.pick(Cmp, right_nan, EQ{}, GT{})
    case False{}:
      match right_nan:
        case True{}:
          LT{}
        case False{}:
          Bool.pick(Cmp, FL.lt(left, right), LT{}, Bool.pick(Cmp, FL.gt(left, right), GT{}, EQ{}))

def float_is_nan(+value: FL.F64) -> Bool:
  Bool.not(FL.eq(value, value))

def f32_compare(+left: FL.F64, +right: FL.F64) -> Cmp:
  f32_compare_nan(float_is_nan(left), float_is_nan(right), left, right)

def bool_compare(left: Bool, right: Bool) -> Cmp:
  match left right:
    case False{} True{}:
      LT{}
    case True{} False{}:
      GT{}
    case _ _:
      EQ{}

type CypherRankedValue is Data:
  ranked_null{}
  ranked_bool{left: Bool, right: Bool}
  ranked_integer{left: U32, right: U32}
  ranked_negative{left: U32, right: U32}
  ranked_negative_positive{magnitude: U32}
  ranked_positive_negative{magnitude: U32}
  ranked_any_integer{left: A.CypherValue, right: A.CypherValue}
  ranked_float{left: FL.F64, right: FL.F64}
  ranked_text{left: String, right: String}
  ranked_list{left: List<&2, A.CypherValue>, right: List<&2, A.CypherValue>}
  ranked_map{left: List<&2, A.CypherMapEntry>, right: List<&2, A.CypherMapEntry>}
  ranked_show{left: A.CypherValue, right: A.CypherValue}
  ranked_cmp{order: Cmp}

def map_entries_are_le(
  left: A.CypherMapEntry,
  right: A.CypherMapEntry
) -> Bool:
  match left right:
    case A.cypher_map_entry{left_key, _} A.cypher_map_entry{right_key, _}:
      Cmp.is_le(String.order(left_key, right_key))

def sort_map_entries(
  entries: List<&2, A.CypherMapEntry>
) -> List<&2, A.CypherMapEntry>:
  List.sort(~A.CypherMapEntry, ~map_entries_are_le, entries)

def temporal_cmp_opt(m: Maybe<&2, Cmp>) -> Cmp:
  match m:
    case Some{c}:
      c
    case None{}:
      EQ{}

# chronological, within one temporal type
def temporal_cmp(left: A.CypherValue, right: A.CypherValue) -> Cmp:
  temporal_cmp_opt(T.temporal_order(True{}, left, right))

def classify_ranked(
  +left: A.CypherValue,
  +right: A.CypherValue
) -> CypherRankedValue:
  match left right:
    case A.cypher_null{} A.cypher_null{}:
      ranked_null{}
    case A.cypher_bool{a} A.cypher_bool{b}:
      ranked_bool{a, b}
    case A.cypher_wide_integer{_, _, _} A.cypher_wide_integer{_, _, _}:
      ranked_any_integer{left, right}
    case A.cypher_wide_integer{_, _, _} A.cypher_integer{_}:
      ranked_any_integer{left, right}
    case A.cypher_integer{_} A.cypher_wide_integer{_, _, _}:
      ranked_any_integer{left, right}
    case A.cypher_wide_integer{_, _, _} A.cypher_negative_integer{_}:
      ranked_any_integer{left, right}
    case A.cypher_negative_integer{_} A.cypher_wide_integer{_, _, _}:
      ranked_any_integer{left, right}
    case A.cypher_integer{a} A.cypher_integer{b}:
      ranked_integer{a, b}
    case A.cypher_negative_integer{a} A.cypher_negative_integer{b}:
      ranked_negative{a, b}
    case A.cypher_negative_integer{a} A.cypher_integer{_}:
      ranked_negative_positive{a}
    case A.cypher_integer{_} A.cypher_negative_integer{b}:
      ranked_positive_negative{b}
    case A.cypher_float{a} A.cypher_float{b}:
      ranked_float{a, b}
    # an integer and a float: compared as numbers
    case A.cypher_float{a} A.cypher_integer{_}:
      ranked_float{a, I.integer_to_float(right)}
    case A.cypher_float{a} A.cypher_negative_integer{_}:
      ranked_float{a, I.integer_to_float(right)}
    case A.cypher_float{a} A.cypher_wide_integer{_, _, _}:
      ranked_float{a, I.integer_to_float(right)}
    case A.cypher_integer{_} A.cypher_float{b}:
      ranked_float{I.integer_to_float(left), b}
    case A.cypher_negative_integer{_} A.cypher_float{b}:
      ranked_float{I.integer_to_float(left), b}
    case A.cypher_wide_integer{_, _, _} A.cypher_float{b}:
      ranked_float{I.integer_to_float(left), b}
    case A.cypher_string{a} A.cypher_string{b}:
      ranked_text{a, b}
    case A.cypher_bytes{a} A.cypher_bytes{b}:
      ranked_list{byte_values(a), byte_values(b)}
    case A.cypher_date{_} A.cypher_date{_}:
      ranked_cmp{temporal_cmp(left, right)}
    case A.cypher_time{_, _} A.cypher_time{_, _}:
      ranked_cmp{temporal_cmp(left, right)}
    case A.cypher_local_time{_} A.cypher_local_time{_}:
      ranked_cmp{temporal_cmp(left, right)}
    case A.cypher_local_datetime{_, _} A.cypher_local_datetime{_, _}:
      ranked_cmp{temporal_cmp(left, right)}
    case A.cypher_datetime{_, _, _, _} A.cypher_datetime{_, _, _, _}:
      ranked_cmp{temporal_cmp(left, right)}
    case A.cypher_duration{_} A.cypher_duration{_}:
      ranked_cmp{temporal_cmp(left, right)}
    case A.cypher_point{a} A.cypher_point{b}:
      ranked_text{a, b}
    case A.cypher_list{a} A.cypher_list{b}:
      ranked_list{a, b}
    case A.cypher_path{a} A.cypher_path{b}:
      ranked_list{a, b}
    case A.cypher_map{a} A.cypher_map{b}:
      ranked_map{sort_map_entries(a), sort_map_entries(b)}
    case A.cypher_node{_} A.cypher_node{_}:
      ranked_show{left, right}
    case A.cypher_relationship{_} A.cypher_relationship{_}:
      ranked_show{left, right}
    case _ _:
      ranked_null{}

def integer_cmp_result(comparison: Maybe<&2, I.CypherIntegerOrder>) -> Cmp:
  match comparison:
    case None{}:
      EQ{}
    case Some{+value}:
      Bool.pick(Cmp, I.integer_order_is_lt(value), LT{}, Bool.pick(Cmp, I.integer_order_is_gt(value), GT{}, EQ{}))

def integer_cmp(left: A.CypherValue, right: A.CypherValue) -> Cmp:
  integer_cmp_result(I.integer_compare(left, right))

def compare_go(
  +fuel: Nat,
  +left: A.CypherValue,
  +right: A.CypherValue,
  mode: CypherCompareMode
) -> Cmp:
  match fuel:
    case 0n:
      EQ{}
    case 1n+next_fuel:
      match mode:
        case compare_values_mode{}:
          compare_go(
            next_fuel,
            left,
            right,
            compare_rank_after{u32_compare(value_rank(left), value_rank(right))}
          )

        case compare_rank_after{order}:
          match order:
            case LT{}:
              LT{}
            case GT{}:
              GT{}
            case EQ{}:
              compare_go(
                next_fuel,
                left,
                right,
                compare_classified_mode{classify_ranked(left, right)}
              )

        case compare_classified_mode{ranked}:
          match ranked:
            case ranked_null{}:
              EQ{}
            case ranked_bool{a, b}:
              bool_compare(a, b)
            case ranked_integer{a, b}:
              u32_compare(a, b)
            case ranked_negative{a, b}:
              u32_compare(b, a)
            case ranked_negative_positive{_}:
              LT{}
            case ranked_positive_negative{_}:
              GT{}
            case ranked_any_integer{a, b}:
              integer_cmp(a, b)
            case ranked_float{a, b}:
              f32_compare(a, b)
            case ranked_text{a, b}:
              String.order(a, b)
            case ranked_list{a, b}:
              compare_go(next_fuel, left, right, compare_lists_mode{a, b})
            case ranked_map{a, b}:
              String.order(
                S.show_value(A.cypher_map{a}),
                S.show_value(A.cypher_map{b})
              )
            case ranked_show{a, b}:
              String.order(S.show_value(a), S.show_value(b))
            case ranked_cmp{order}:
              order

        case compare_lists_mode{left_items, right_items}:
          match left_items right_items:
            case Nil{} Nil{}:
              EQ{}
            case Nil{} _:
              LT{}
            case _ Nil{}:
              GT{}
            case left_head <> left_rest right_head <> right_rest:
              compare_go(
                next_fuel,
                left,
                right,
                compare_list_head_after{
                  compare_go(
                    next_fuel,
                    left_head,
                    right_head,
                    compare_values_mode{}
                  ),
                  left_rest,
                  right_rest,
                }
              )

        case compare_list_head_after{order, left_rest, right_rest}:
          match order:
            case EQ{}:
              compare_go(
                next_fuel,
                left,
                right,
                compare_lists_mode{left_rest, right_rest}
              )
            case LT{}:
              LT{}
            case GT{}:
              GT{}

def compare_values(left: A.CypherValue, right: A.CypherValue) -> Cmp:
  compare_go(4096n, left, right, compare_values_mode{})

def values_are_le(left: A.CypherValue, right: A.CypherValue) -> Bool:
  Cmp.is_le(compare_values(left, right))

def sort_values(values: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  List.sort(~A.CypherValue, ~values_are_le, values)

# --- Laws --------------------------------------------------------------------

law orders_integers:
  {[
    compare_values(A.cypher_integer{1}, A.cypher_integer{2}),
    compare_values(A.cypher_integer{2}, A.cypher_integer{2}),
    compare_values(A.cypher_integer{3}, A.cypher_integer{2}),
  ] == [LT{}, EQ{}, GT{}] : List<&2, Cmp>}

def orders_integers():
  {==}

law orders_signed_integers:
  {[
    compare_values(A.cypher_negative_integer{2}, A.cypher_integer{1}),
    compare_values(A.cypher_negative_integer{2}, A.cypher_negative_integer{3}),
  ] == [LT{}, GT{}] : List<&2, Cmp>}

def orders_signed_integers():
  {==}

law orders_lists_lexicographically:
  {compare_values(
    A.cypher_list{[A.cypher_integer{1}, A.cypher_integer{3}]},
    A.cypher_list{[A.cypher_integer{1}, A.cypher_integer{2}]}
  ) == GT{} : Cmp}

def orders_lists_lexicographically():
  {==}

law sorts_values_deterministically:
  {sort_values([
    A.cypher_integer{3},
    A.cypher_null{},
    A.cypher_integer{1},
    A.cypher_integer{2},
  ]) == [
    A.cypher_integer{1},
    A.cypher_integer{2},
    A.cypher_integer{3},
    A.cypher_null{},
  ] : List<&2, A.CypherValue>}

def sorts_values_deterministically():
  {==}
