import Base
import ./Ast.bend as A
import ./Order.bend as O

# Reusable projection operations: deduplication, ordering, SKIP, and LIMIT.

def values_are_eq(left: A.CypherValue, right: A.CypherValue) -> Bool:
  Cmp.is_eq(O.compare_values(left, right))

def dedup_values_go(
  values: List<&2, A.CypherValue>,
  +acc: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match values:
    case Nil{}:
      List.reverse(&2, A.CypherValue, acc)
    case +value <> rest:
      +keep = Bool.not(List.contains(
        ~A.CypherValue,
        ~values_are_eq,
        acc,
        value
      ))
      dedup_values_go(
        rest,
        Bool.pick(List<&2, A.CypherValue>, keep, value <> acc, acc)
      )

def dedup_values(values: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  dedup_values_go(values, Nil{})

def sort_values_desc(values: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  List.reverse(&2, A.CypherValue, O.sort_values(values))

def drop_values_go(
  count: Nat,
  values: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match count:
    case 0n:
      values
    case 1n+next_count:
      match values:
        case Nil{}:
          Nil{}
        case _ <> rest:
          drop_values_go(next_count, rest)

def drop_values(count: Nat, values: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  drop_values_go(count, values)

def take_values_go(
  count: Nat,
  values: List<&2, A.CypherValue>,
  +acc: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match count:
    case 0n:
      List.reverse(&2, A.CypherValue, acc)
    case 1n+next_count:
      match values:
        case Nil{}:
          List.reverse(&2, A.CypherValue, acc)
        case +value <> rest:
          take_values_go(next_count, rest, value <> acc)

def take_values(count: Nat, values: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  take_values_go(count, values, Nil{})

def limit_values(
  limit: Maybe<&2, Nat>,
  values: List<&2, A.CypherValue>
) -> List<&2, A.CypherValue>:
  match limit:
    case None{}:
      values
    case Some{count}:
      take_values(count, values)

# --- Laws --------------------------------------------------------------------

law deduplicates_values_stably:
  {dedup_values([
    A.cypher_integer{2},
    A.cypher_integer{1},
    A.cypher_integer{2},
    A.cypher_integer{3},
    A.cypher_integer{1},
  ]) == [
    A.cypher_integer{2},
    A.cypher_integer{1},
    A.cypher_integer{3},
  ] : List<&2, A.CypherValue>}

def deduplicates_values_stably():
  {==}

law applies_skip_and_limit:
  {limit_values(Some{2n}, drop_values(1n, [
    A.cypher_integer{1},
    A.cypher_integer{2},
    A.cypher_integer{3},
    A.cypher_integer{4},
  ])) == [
    A.cypher_integer{2},
    A.cypher_integer{3},
  ] : List<&2, A.CypherValue>}

def applies_skip_and_limit():
  {==}

law sorts_descending:
  {sort_values_desc([
    A.cypher_integer{1},
    A.cypher_integer{3},
    A.cypher_integer{2},
  ]) == [
    A.cypher_integer{3},
    A.cypher_integer{2},
    A.cypher_integer{1},
  ] : List<&2, A.CypherValue>}

def sorts_descending():
  {==}
