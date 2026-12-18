import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Show.bend as S
import ./Integer.bend as I
import ./Word64.bend as W
import ./Temporal.bend as T

# Deterministic total ordering for openCypher values.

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
  ranked_float{left: FL.F64, right: FL.F64}
  ranked_text{left: String, right: String}
  ranked_bytes{left: List<&2, U32>, right: List<&2, U32>}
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
    case A.cypher_integer{a} A.cypher_integer{b}:
      ranked_cmp{W.i64_cmp(a, b)}
    case A.cypher_float{a} A.cypher_float{b}:
      ranked_float{a, b}
    # an integer and a float: compared as numbers, exactly; NaN above them
    case A.cypher_float{+a} A.cypher_integer{b}:
      ranked_cmp{Bool.pick(Cmp, FL.is_nan(a), GT{}, FL.f64_cmp_i64(a, b))}
    case A.cypher_integer{a} A.cypher_float{+b}:
      ranked_cmp{Bool.pick(Cmp, FL.is_nan(b), LT{}, FL.i64_cmp_f64(a, b))}
    case A.cypher_string{a} A.cypher_string{b}:
      ranked_text{a, b}
    case A.cypher_bytes{a} A.cypher_bytes{b}:
      ranked_bytes{a, b}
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
    case A.cypher_map{a} A.cypher_map{b}:
      ranked_map{sort_map_entries(a), sort_map_entries(b)}
    case A.cypher_node{_} A.cypher_node{_}:
      ranked_show{left, right}
    case A.cypher_relationship{_} A.cypher_relationship{_}:
      ranked_show{left, right}
    case _ _:
      ranked_null{}

# a list's order after its first items: the earlier items' order, or this one
def compare_after(before: Cmp, +order: Cmp) -> Cmp:
  match before:
    case EQ{}:
      order
    case _:
      before

# bytes, byte by byte, then by length (as lists of their integers would compare)
def bytes_compare(left: List<&2, U32>, right: List<&2, U32>) -> Cmp:
  match left right:
    case Nil{} Nil{}:
      EQ{}
    case Nil{} _:
      LT{}
    case _ Nil{}:
      GT{}
    case x <> xs y <> ys:
      compare_after(u32_compare(x, y), bytes_compare(xs, ys))

def compare_ranked(ranked: CypherRankedValue) -> Cmp:
  match ranked:
    case ranked_null{}:
      EQ{}
    case ranked_bool{a, b}:
      bool_compare(a, b)
    case ranked_float{a, b}:
      f32_compare(a, b)
    case ranked_text{a, b}:
      String.order(a, b)
    case ranked_bytes{a, b}:
      bytes_compare(a, b)
    case ranked_map{a, b}:
      String.order(
        S.show_value(A.cypher_map{a}),
        S.show_value(A.cypher_map{b})
      )
    case ranked_show{a, b}:
      String.order(S.show_value(a), S.show_value(b))
    case ranked_cmp{order}:
      order

def compare_rank_then(order: Cmp, +left: A.CypherValue, +right: A.CypherValue) -> Cmp:
  match order:
    case EQ{}:
      compare_ranked(classify_ranked(left, right))
    case _:
      order

# two values that are not both lists nor both paths: by rank, then within it
def compare_scalar(+left: A.CypherValue, +right: A.CypherValue) -> Cmp:
  compare_rank_then(u32_compare(value_rank(left), value_rank(right)), left, right)

# A structural recursion on the left value. Lists (and paths) compare item by
# item, then by length: the walk goes on with both rests, carrying the order of
# the items so far (`before`, EQ to start), and stops at the first that differ.
def compare_go(
  +left: A.CypherValue,
  +right: A.CypherValue,
  before: Cmp
) -> Cmp:
  match left right:
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}}:
      before
    case A.cypher_list{Nil{}} A.cypher_list{_}:
      compare_after(before, LT{})
    case A.cypher_list{_} A.cypher_list{Nil{}}:
      compare_after(before, GT{})
    case A.cypher_list{x <> xs} A.cypher_list{y <> ys}:
      match before:
        case EQ{}:
          compare_go(A.cypher_list{xs}, A.cypher_list{ys}, compare_go(x, y, EQ{}))
        case _:
          before
    case A.cypher_path{Nil{}} A.cypher_path{Nil{}}:
      before
    case A.cypher_path{Nil{}} A.cypher_path{_}:
      compare_after(before, LT{})
    case A.cypher_path{_} A.cypher_path{Nil{}}:
      compare_after(before, GT{})
    case A.cypher_path{x <> xs} A.cypher_path{y <> ys}:
      match before:
        case EQ{}:
          compare_go(A.cypher_path{xs}, A.cypher_path{ys}, compare_go(x, y, EQ{}))
        case _:
          before
    case _ _:
      compare_scalar(left, right)

def compare_values(left: A.CypherValue, right: A.CypherValue) -> Cmp:
  compare_go(left, right, EQ{})
