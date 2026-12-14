import Base
import ./Float64.bend as FL
import ./Word64.bend as W
import ./Tokens.bend as T

# Complete openCypher abstract syntax.
#
# This file intentionally defines the whole language surface before writing a
# parser or evaluator. The types below cover:
#
#   - reading queries: MATCH, OPTIONAL MATCH, UNWIND, WITH, CALL, RETURN
#   - query composition: UNION / UNION ALL
#   - expressions, predicates, functions, aggregations, comprehensions
#   - node and relationship patterns, including variable-length paths
#   - updates: CREATE, MERGE, SET, DELETE, REMOVE, FOREACH
#   - procedure calls with YIELD
#   - scripts with BEGIN / COMMIT / ROLLBACK statements
#
# Semantic laws and conformance tests are added in later stages.

# --- Runtime values ----------------------------------------------------------

type CypherMapEntry is Data:
  cypher_map_entry{key: String, value: CypherValue}

type CypherNodeValue is Data:
  cypher_node_value{
    id: String,
    labels: List<&2, String>,
    properties: List<&2, CypherMapEntry>,
  }

type CypherRelationshipValue is Data:
  cypher_relationship_value{
    id: String,
    kind: String,
    start: String,
    end: String,
    properties: List<&2, CypherMapEntry>,
  }

# --- Temporal values ----------------------------------------------------------
#
# Structured, canonical: two equal values have the same fields. Signed numbers
# are two's complement: a year and a zone offset (in seconds) in one U32, a
# duration's months, days and seconds in a W.W64 (high word, low word).

# a proleptic Gregorian date (year signed)
type CypherDate is Data:
  cypher_ymd{year: U32, month: U32, day: U32}

# a time of day: nano is the nanosecond of the second
type CypherClock is Data:
  cypher_hms{hour: U32, minute: U32, second: U32, nano: U32}

# months, days and seconds signed; nanos from 0 to 999999999 (added to seconds)
type CypherDuration is Data:
  cypher_dur{months: W.W64, days: W.W64, seconds: W.W64, nanos: U32}

type CypherValue is Data:
  cypher_null{}
  cypher_bool{value: Bool}
  cypher_integer{value: W.W64}
  cypher_float{value: FL.F64}
  cypher_string{value: String}
  cypher_bytes{value: List<&2, U32>}
  cypher_date{date: CypherDate}
  cypher_time{clock: CypherClock, offset: U32}
  cypher_local_time{clock: CypherClock}
  cypher_local_datetime{date: CypherDate, clock: CypherClock}
  cypher_datetime{date: CypherDate, clock: CypherClock, offset: U32, zone: String}
  cypher_duration{duration: CypherDuration}
  cypher_point{value: String}
  cypher_list{value: List<&2, CypherValue>}
  cypher_map{value: List<&2, CypherMapEntry>}
  cypher_node{value: CypherNodeValue}
  cypher_relationship{value: CypherRelationshipValue}
  cypher_path{value: List<&2, CypherValue>}

# --- Expressions -------------------------------------------------------------

type CypherUnaryOp is Data:
  unary_not{}
  unary_plus{}
  unary_minus{}

type CypherBinaryOp is Data:
  binary_or{}
  binary_xor{}
  binary_and{}
  binary_eq{}
  binary_neq{}
  binary_lt{}
  binary_le{}
  binary_gt{}
  binary_ge{}
  binary_in{}
  binary_starts_with{}
  binary_ends_with{}
  binary_contains{}
  binary_add{}
  binary_sub{}
  binary_mul{}
  binary_div{}
  binary_mod{}
  binary_pow{}
  binary_is_null{}
  binary_is_not_null{}

type CypherCaseBranch is Data:
  cypher_case_branch{
    input: Maybe<&2, CypherExpr>,
    when: CypherExpr,
    then: CypherExpr,
  }

type CypherQuantifierKind is Data:
  quantifier_none{}
  quantifier_all{}
  quantifier_any{}
  quantifier_single{}

type CypherExpr is Data:
  expr_literal{value: CypherValue}
  expr_variable{name: String}
  expr_parameter{name: String}
  expr_property{base: CypherExpr, name: String}
  expr_label_test{base: CypherExpr, label: String}
  expr_index{base: CypherExpr, index: CypherExpr}
  expr_slice{
    base: CypherExpr,
    start: Maybe<&2, CypherExpr>,
    end: Maybe<&2, CypherExpr>,
    step: Maybe<&2, CypherExpr>,
  }
  expr_unary{op: CypherUnaryOp, arg: CypherExpr}
  expr_binary{op: CypherBinaryOp, left: CypherExpr, right: CypherExpr}
  expr_function{
    name: String,
    args: List<&2, CypherExpr>,
    distinct: Bool,
  }
  expr_case{
    input: Maybe<&2, CypherExpr>,
    branches: List<&2, CypherCaseBranch>,
    fallback: Maybe<&2, CypherExpr>,
  }
  expr_list{items: List<&2, CypherExpr>}
  expr_map{items: List<&2, CypherMapEntryExpr>}
  expr_list_comprehension{
    variable: String,
    list: CypherExpr,
    where_expr: Maybe<&2, CypherExpr>,
    projection: CypherExpr,
  }
  expr_pattern{pattern: CypherPattern}
  expr_count_star{}
  expr_star{}
  expr_all{}
  expr_quantifier{
    kind: CypherQuantifierKind,
    variable: String,
    list: CypherExpr,
    where_expr: CypherExpr,
  }
  expr_exists{pattern: CypherPattern}
  # EXISTS { ... }: the tokens between the braces, parsed and run as a query when evaluated
  expr_exists_subquery{tokens: List<&2, T.CypherToken>}
  # COUNT { ... }: the number of rows the subquery yields
  expr_count_subquery{tokens: List<&2, T.CypherToken>}
  expr_pattern_comprehension{
    variable: String,
    pattern: CypherPattern,
    where_expr: Maybe<&2, CypherExpr>,
    projection: CypherExpr,
  }
  # reduce(accumulator = init, variable IN list | expression)
  expr_reduce{
    accumulator: String,
    init: CypherExpr,
    variable: String,
    list: CypherExpr,
    expression: CypherExpr,
  }

# Map literals use expressions rather than runtime values.
type CypherMapEntryExpr is Data:
  cypher_map_entry_expr{key: String, value: CypherExpr}

# --- Graph patterns ----------------------------------------------------------

type CypherDirection is Data:
  direction_left{}
  direction_right{}
  direction_both{}
  direction_none{}

type CypherRange is Data:
  range_none{}
  range_exact{value: U32}
  range_bounds{
    minimum: Maybe<&2, U32>,
    maximum: Maybe<&2, U32>,
  }

type CypherNodePattern is Data:
  cypher_node_pattern{
    variable: Maybe<&2, String>,
    labels: List<&2, String>,
    properties: Maybe<&2, CypherExpr>,
    predicate: Maybe<&2, CypherExpr>,
  }

type CypherRelationshipPattern is Data:
  cypher_relationship_pattern{
    direction: CypherDirection,
    variable: Maybe<&2, String>,
    kinds: List<&2, String>,
    range: CypherRange,
    properties: Maybe<&2, CypherExpr>,
    predicate: Maybe<&2, CypherExpr>,
  }

type CypherRelationshipSegment is Data:
  cypher_relationship_segment{
    relationship: CypherRelationshipPattern,
    node: CypherNodePattern,
  }

type CypherPatternChain is Data:
  cypher_pattern_chain{
    start: CypherNodePattern,
    segments: List<&2, CypherRelationshipSegment>,
  }

type CypherPatternPart is Data:
  pattern_part_anonymous{chain: CypherPatternChain}
  pattern_part_named{
    variable: String,
    chain: CypherPatternChain,
  }
  # [p =] shortestPath(chain) / allShortestPaths(chain) (all: True)
  pattern_part_shortest{
    variable: Maybe<&2, String>,
    all: Bool,
    chain: CypherPatternChain,
  }

type CypherPattern is Data:
  cypher_pattern{parts: List<&2, CypherPatternPart>}

# --- Projection and ordering -------------------------------------------------

# `text`: the item's source text (an unaliased item's column name), "" if unknown.
type CypherReturnItem is Data:
  cypher_return_item{
    expression: CypherExpr,
    alias: Maybe<&2, String>,
    text: String,
  }

type CypherSortOrder is Data:
  sort_ascending{}
  sort_descending{}

type CypherSortItem is Data:
  cypher_sort_item{
    expression: CypherExpr,
    order: CypherSortOrder,
  }

type CypherProjection is Data:
  cypher_projection{
    distinct: Bool,
    items: List<&2, CypherReturnItem>,
    where_expr: Maybe<&2, CypherExpr>,
    order: List<&2, CypherSortItem>,
    skip: Maybe<&2, CypherExpr>,
    limit: Maybe<&2, CypherExpr>,
  }

# --- Reading clauses ---------------------------------------------------------

type CypherReadingClause is Data:
  clause_match{
    optional: Bool,
    pattern: CypherPattern,
    where_expr: Maybe<&2, CypherExpr>,
  }
  clause_unwind{
    expression: CypherExpr,
    variable: String,
  }
  clause_with{projection: CypherProjection}
  clause_call{call: CypherProcedureCall}
  # CALL { ... }: the tokens between the braces, parsed and run per row when evaluated
  clause_subquery{tokens: List<&2, T.CypherToken>}
  # MANDATORY MATCH (openCypher 9): a MATCH that fails the query when an input
  # row has no match
  clause_mandatory_match{
    pattern: CypherPattern,
    where_expr: Maybe<&2, CypherExpr>,
  }

type CypherYieldItem is Data:
  cypher_yield_item{
    name: String,
    alias: Maybe<&2, String>,
  }

type CypherProcedureCall is Data:
  cypher_procedure_call{
    namespace: Maybe<&2, String>,
    name: String,
    args: List<&2, CypherExpr>,
    yield_items: List<&2, CypherYieldItem>,
    where_expr: Maybe<&2, CypherExpr>,
  }

# --- Updating clauses --------------------------------------------------------

type CypherLabelOperation is Data:
  label_operation_set{}
  label_operation_add{}
  label_operation_remove{}

type CypherSetItem is Data:
  set_property{target: CypherExpr, value: CypherExpr}
  set_variable{variable: String, value: CypherExpr}
  set_labels{variable: String, labels: List<&2, String>}
  set_label_update{
    variable: String,
    operation: CypherLabelOperation,
    value: CypherExpr,
  }
  set_map_append{variable: String, value: CypherExpr}

type CypherRemoveItem is Data:
  remove_property{target: CypherExpr}
  remove_labels{variable: String, labels: List<&2, String>}

type CypherMergeAction is Data:
  merge_on_create{items: List<&2, CypherSetItem>}
  merge_on_match{items: List<&2, CypherSetItem>}

type CypherUpdatingClause is Data:
  clause_create{pattern: CypherPattern}
  clause_merge{
    pattern: CypherPattern,
    actions: List<&2, CypherMergeAction>,
  }
  clause_set{items: List<&2, CypherSetItem>}
  clause_delete{
    detach: Bool,
    expressions: List<&2, CypherExpr>,
  }
  clause_remove{items: List<&2, CypherRemoveItem>}
  clause_foreach{
    variable: String,
    list: CypherExpr,
    updates: List<&2, CypherUpdatingClause>,
  }

# --- Complete queries and scripts -------------------------------------------

type CypherQueryClause is Data:
  clause_reading{reading: CypherReadingClause}
  clause_updating{updating: CypherUpdatingClause}

type CypherQuery is Data:
  query_single{
    clauses: List<&2, CypherQueryClause>,
    projection: Maybe<&2, CypherProjection>,
  }
  query_union{
    branches: List<&2, CypherQuery>,
    all: Bool,
  }

type CypherStatement is Data:
  statement_query{query: CypherQuery}
  statement_begin{}
  statement_commit{}
  statement_rollback{}

type CypherScript is Data:
  cypher_script{statements: List<&2, CypherStatement>}

# --- Small AST fixtures ------------------------------------------------------
#
# These values are deliberately tiny. Their purpose is to make sure the full
# AST is inhabited and can be checked before parser/evaluator work begins.

def sample_variable() -> CypherExpr:
  expr_variable{"a"}

def sample_property() -> CypherExpr:
  expr_property{sample_variable(), "name"}

def sample_predicate() -> CypherExpr:
  expr_binary{
    binary_eq{},
    sample_property(),
    expr_literal{cypher_string{"alpha"}},
  }

def sample_node_pattern() -> CypherNodePattern:
  cypher_node_pattern{
    Some{"a"},
    ["Person"],
    None{},
    None{},
  }

def sample_relationship_pattern() -> CypherRelationshipPattern:
  cypher_relationship_pattern{
    direction_right{},
    Some{"r"},
    ["KNOWS"],
    range_none{},
    None{},
    None{},
  }

def sample_pattern() -> CypherPattern:
  cypher_pattern{
    [ pattern_part_anonymous{
        cypher_pattern_chain{
          sample_node_pattern(),
          [
            cypher_relationship_segment{
              sample_relationship_pattern(),
              cypher_node_pattern{
                Some{"b"},
                ["Person"],
                None{},
                None{},
              },
            },
          ],
        },
      }
    ],
  }

def sample_match_clause() -> CypherReadingClause:
  clause_match{
    False{},
    sample_pattern(),
    Some{sample_predicate()},
  }

def sample_return_projection() -> CypherProjection:
  cypher_projection{
    False{},
    [
      cypher_return_item{
        sample_variable(),
        Some{"a"}, ""},
    ],
    None{},
    [
      cypher_sort_item{
        sample_variable(),
        sort_ascending{},
      },
    ],
    None{},
    None{},
  }

def sample_query() -> CypherQuery:
  query_single{
    [clause_reading{sample_match_clause()}],
    Some{sample_return_projection()},
  }

def sample_script() -> CypherScript:
  cypher_script{
    [
      statement_query{sample_query()},
      statement_begin{},
      statement_commit{},
    ],
  }

def yield_columns(items: List<&2, CypherYieldItem>) -> List<&2, String>:
  match items:
    case Nil{}:
      Nil{}
    case cypher_yield_item{name, None{}} <> rest:
      name <> yield_columns(rest)
    case cypher_yield_item{_, Some{alias}} <> rest:
      alias <> yield_columns(rest)

def clauses_lead_with_with(clauses: List<&2, CypherQueryClause>) -> Bool:
  match clauses:
    case clause_reading{clause_with{_}} <> _:
      True{}
    case _:
      False{}

def map_entry_values(entries: List<&2, CypherMapEntryExpr>) -> List<&2, CypherExpr>:
  match entries:
    case Nil{}:
      Nil{}
    case cypher_map_entry_expr{_, value} <> rest:
      value <> map_entry_values(rest)

def maybe_list(+value: Maybe<&2, CypherExpr>) -> List<&2, CypherExpr>:
  match value:
    case None{}:
      Nil{}
    case Some{expr}:
      [expr]

# --- AST sanity laws ---------------------------------------------------------

law sample_query_is_single:
  {sample_query() == query_single{
    [clause_reading{clause_match{False{}, sample_pattern(), Some{sample_predicate()}}}],
    Some{sample_return_projection()},
  } : CypherQuery}

def sample_query_is_single():
  {==}

law sample_script_is_inhabited:
  {sample_script() == cypher_script{
    [statement_query{sample_query()}, statement_begin{}, statement_commit{}]
  } : CypherScript}

def sample_script_is_inhabited():
  {==}

# integers: n, -m, and a 64-bit two's complement value by its words
def int(n: U32) -> CypherValue:
  cypher_integer{W.W64{0, n}}

def neg_int(m: U32) -> CypherValue:
  cypher_integer{W.i64_neg(W.W64{0, m})}

def i64(hi: U32, lo: U32) -> CypherValue:
  cypher_integer{W.W64{hi, lo}}
