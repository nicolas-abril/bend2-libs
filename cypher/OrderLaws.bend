import Base
import ./Float64.bend as FL
import ./Ast.bend as A
import ./Show.bend as S
import ./Integer.bend as I
import ./Word64.bend as W
import ./Temporal.bend as T
import ./Order.bend as O

# The laws of Order.bend.

def values_are_le(left: A.CypherValue, right: A.CypherValue) -> Bool:
  Cmp.is_le(O.compare_values(left, right))

def sort_values(values: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  List.sort(~A.CypherValue, ~values_are_le, values)

# --- Laws --------------------------------------------------------------------

law orders_integers:
  {[
    O.compare_values(A.int(1), A.int(2)),
    O.compare_values(A.int(2), A.int(2)),
    O.compare_values(A.int(3), A.int(2)),
  ] == [LT{}, EQ{}, GT{}] : List<&2, Cmp>}

def orders_integers():
  {==}

law orders_signed_integers:
  {[
    O.compare_values(A.neg_int(2), A.int(1)),
    O.compare_values(A.neg_int(2), A.neg_int(3)),
  ] == [LT{}, GT{}] : List<&2, Cmp>}

def orders_signed_integers():
  {==}

law orders_lists_lexicographically:
  {O.compare_values(
    A.cypher_list{[A.int(1), A.int(3)]},
    A.cypher_list{[A.int(1), A.int(2)]}
  ) == GT{} : Cmp}

def orders_lists_lexicographically():
  {==}

law sorts_values_deterministically:
  {sort_values([
    A.int(3),
    A.cypher_null{},
    A.int(1),
    A.int(2),
  ]) == [
    A.int(1),
    A.int(2),
    A.int(3),
    A.cypher_null{},
  ] : List<&2, A.CypherValue>}

def sorts_values_deterministically():
  {==}
