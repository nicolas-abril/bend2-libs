import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Integer.bend as I
import ./Temporal.bend as T
import ./Show.bend as S

# The laws of Show.bend.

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
