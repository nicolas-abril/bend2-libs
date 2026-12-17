import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Integer.bend as I
import ./Temporal.bend as T
import ./Show.bend as S

# The laws of Show.bend.

# n nulls before acc
def nulls(n: Nat, +acc: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match n:
    case 0n:
      acc
    case 1n+p:
      nulls(p, A.cypher_null{} <> acc)

# --- Laws --------------------------------------------------------------------

law shows_scalar_values:
  {[
    S.show_value(A.cypher_null{}),
    S.show_value(A.cypher_bool{True{}}),
    S.show_value(A.int(42)),
    S.show_value(A.cypher_string{"Ada"}),
  ] == ["null", "true", "42", "'Ada'"] : List<&2, String>}

def shows_scalar_values():
  {==}

law shows_nested_values:
  {S.show_value(A.cypher_list{
    [
      A.int(1),
      A.cypher_map{[A.cypher_map_entry{"ok", A.cypher_bool{True{}}}]},
    ]
  }) == "[1, {ok: true}]" : String}

def shows_nested_values():
  {==}

law shows_temporal_value:
  {S.show_value(A.cypher_date{A.cypher_ymd{2026, 11, 27}}) == "DATE '2026-11-27'" : String}

def shows_temporal_value():
  {==}

# a list past the step bound the formatting had (4096): "null, " 2100
# times, less the last separator, and the brackets
law shows_long_lists:
  {String.length(S.show_value(A.cypher_list{nulls(2100n, Nil{})})) == 12600n : Nat}

def shows_long_lists():
  {==}

law shows_bytes_paths_and_empty_collections:
  {[
    S.show_value(A.cypher_bytes{[0, 255]}),
    S.show_value(A.cypher_bytes{Nil{}}),
    S.show_value(A.cypher_path{[A.int(1), A.cypher_list{Nil{}}]}),
    S.show_value(A.cypher_map{Nil{}}),
    S.show_value(A.cypher_map{[A.cypher_map_entry{"a", A.cypher_map{[A.cypher_map_entry{"b", A.cypher_null{}}]}}, A.cypher_map_entry{"c", A.int(2)}]}),
  ] == ["[0, 255]", "[]", "[1, []]", "{}", "{a: {b: null}, c: 2}"] : List<&2, String>}

def shows_bytes_paths_and_empty_collections():
  {==}
