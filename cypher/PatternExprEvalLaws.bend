import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternEval.bend as PE
import ./Tokens.bend as T
import ./PatternExprEval.bend as PX

# The laws of PatternExprEval.bend.

# --- Laws --------------------------------------------------------------------

def path_pattern() -> A.CypherPattern:
  A.cypher_pattern{
    [A.pattern_part_anonymous{
      A.cypher_pattern_chain{
        A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
        [
          A.cypher_relationship_segment{
            A.cypher_relationship_pattern{
              A.direction_right{},
              Some{"r"},
              ["R"],
              A.range_none{},
              None{},
              None{},
            },
            A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
          },
        ],
      },
    }]
  }

def path_database() -> R.CypherDatabase:
  R.cypher_database{
    [
      A.cypher_node_value{"a", Nil{}, Nil{}},
      A.cypher_node_value{"b", Nil{}, Nil{}},
    ],
    [A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}],
  }

law exists_pattern_is_boolean:
  {PX.eval_pattern_expression(
    A.expr_exists{path_pattern()},
    path_database(),
    Nil{},
    Nil{}
  ) == R.eval_ok{A.cypher_bool{True{}}} : R.CypherEval<A.CypherValue>}

def exists_pattern_is_boolean():
  {==}

law pattern_comprehension_projects_matches:
  {PX.eval_pattern_expression(
    A.expr_pattern_comprehension{
      "p",
      path_pattern(),
      None{},
      A.expr_variable{"b"},
    },
    path_database(),
    Nil{},
    Nil{}
  ) == R.eval_ok{A.cypher_list{
    [A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}}]
  }} : R.CypherEval<A.CypherValue>}

def pattern_comprehension_projects_matches():
  {==}

law pattern_expression_returns_paths:
  {PX.eval_pattern_expression(
    A.expr_pattern{path_pattern()},
    path_database(),
    Nil{},
    Nil{}
  ) == R.eval_ok{A.cypher_list{
    [A.cypher_path{
      [
        A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}},
        A.cypher_relationship{A.cypher_relationship_value{"r", "R", "a", "b", Nil{}}},
        A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}},
      ]
    }]
  }} : R.CypherEval<A.CypherValue>}

def pattern_expression_returns_paths():
  {==}

# patterns under CASE are rewritten too
law case_branch_pattern_comprehension:
  {PX.eval_expression(
    A.expr_case{
      None{},
      [A.cypher_case_branch{None{}, A.expr_literal{A.cypher_bool{True{}}}, A.expr_pattern_comprehension{"", path_pattern(), None{}, A.expr_variable{"b"}}}],
      Some{A.expr_list{Nil{}}},
    },
    path_database(),
    Nil{},
    Nil{}
  ) == R.eval_ok{A.cypher_list{[A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}}]}} : R.CypherEval<A.CypherValue>}

def case_branch_pattern_comprehension():
  {==}

# a subquery's value comes from the hook's rows: COUNT counts them, EXISTS tests them
def two_rows_hook(db: R.CypherDatabase, params: List<&2, R.CypherBinding>, request: PX.CypherSubquery, env: List<&2, R.CypherBinding>) -> R.CypherEval<PX.CypherSubqueryResult>:
  R.eval_ok{PX.subquery_result{db, 0, [Nil{}, Nil{}]}}

law subquery_values_come_from_the_hook:
  {[
    PX.eval_expression_with(~two_rows_hook, A.expr_binary{A.binary_add{}, A.expr_count_subquery{Nil{}}, A.expr_literal{A.int(1)}}, path_database(), Nil{}, Nil{}),
    PX.eval_expression_with(~two_rows_hook, A.expr_list{[A.expr_exists_subquery{Nil{}}]}, path_database(), Nil{}, Nil{})
  ] == [
    R.eval_ok{A.int(3)},
    R.eval_ok{A.cypher_list{[A.cypher_bool{True{}}]}}
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def subquery_values_come_from_the_hook():
  {==}

# a pattern in a pattern comprehension's WHERE (alone or under NOT, AND, OR,
# XOR) is an existence test: [(a)-[r:R]->(b) WHERE (b)-[:R]->(a) | b] keeps
# the matches with a way back
def back_pattern() -> A.CypherPattern:
  A.cypher_pattern{
    [A.pattern_part_anonymous{
      A.cypher_pattern_chain{
        A.cypher_node_pattern{Some{"b"}, Nil{}, None{}, None{}},
        [
          A.cypher_relationship_segment{
            A.cypher_relationship_pattern{A.direction_right{}, None{}, ["R"], A.range_none{}, None{}, None{}},
            A.cypher_node_pattern{Some{"a"}, Nil{}, None{}, None{}},
          },
        ],
      },
    }]
  }

def cycle_database() -> R.CypherDatabase:
  R.cypher_database{
    [
      A.cypher_node_value{"a", Nil{}, Nil{}},
      A.cypher_node_value{"b", Nil{}, Nil{}},
      A.cypher_node_value{"c", Nil{}, Nil{}},
    ],
    [
      A.cypher_relationship_value{"r1", "R", "a", "b", Nil{}},
      A.cypher_relationship_value{"r2", "R", "b", "a", Nil{}},
      A.cypher_relationship_value{"r3", "R", "a", "c", Nil{}},
    ],
  }

def where_comprehension(where_expr: A.CypherExpr) -> R.CypherEval<A.CypherValue>:
  PX.eval_expression(
    A.expr_pattern_comprehension{"", path_pattern(), Some{where_expr}, A.expr_variable{"b"}},
    cycle_database(),
    Nil{},
    Nil{}
  )

law pattern_comprehension_where_pattern_is_a_test:
  {[
    where_comprehension(A.expr_pattern{back_pattern()}),
    where_comprehension(A.expr_unary{A.unary_not{}, A.expr_pattern{back_pattern()}}),
    where_comprehension(A.expr_binary{A.binary_and{}, A.expr_literal{A.cypher_bool{True{}}}, A.expr_pattern{back_pattern()}}),
    where_comprehension(A.expr_binary{A.binary_xor{}, A.expr_literal{A.cypher_bool{True{}}}, A.expr_pattern{back_pattern()}}),
  ] == [
    R.eval_ok{A.cypher_list{[A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}}, A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}}]}},
    R.eval_ok{A.cypher_list{[A.cypher_node{A.cypher_node_value{"c", Nil{}, Nil{}}}]}},
    R.eval_ok{A.cypher_list{[A.cypher_node{A.cypher_node_value{"b", Nil{}, Nil{}}}, A.cypher_node{A.cypher_node_value{"a", Nil{}, Nil{}}}]}},
    R.eval_ok{A.cypher_list{[A.cypher_node{A.cypher_node_value{"c", Nil{}, Nil{}}}]}},
  ] : List<&2, R.CypherEval<A.CypherValue>>}

def pattern_comprehension_where_pattern_is_a_test():
  {==}
