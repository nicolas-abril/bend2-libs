import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Integer.bend as I
import ./PatternEval.bend as PE
import ./ProjectionEval.bend as PRJ
import ./ProcedureEval.bend as PR
import ./PatternExprEval.bend as PX
import ./UpdateEval.bend as UE
import ./Tokens.bend as T
import ./Parser.bend as P
import ./QueryParser.bend as QP
import ./ExtendedParser.bend as XP
import ./QueryEval.bend as QE

# The laws of QueryEval.bend.

# --- Laws --------------------------------------------------------------------

law empty_match_returns_no_rows:
  {QE.eval_query_default(
    A.query_single{
      [
        A.clause_reading{
          A.clause_match{
            False{},
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{Some{"a"}, ["Missing"], None{}, None{}},
                  Nil{},
                }
              }]
            },
            None{},
          }
        }
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"a"}, None{}, ""}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    },
    R.empty_database(),
    Nil{},
    PR.builtin_procedures()
  ) == R.eval_ok{
    QE.cypher_query_result{R.empty_database(), ["a"], Nil{}}
  } : R.CypherEval<QE.CypherQueryResult>}

def empty_match_returns_no_rows():
  {==}

law unwind_and_return_preserves_values:
  {QE.eval_query_default(
    A.query_single{
      [
        A.clause_reading{
          A.clause_unwind{
            A.expr_list{
              [A.expr_literal{A.int(1)}, A.expr_literal{A.int(2)}]
            },
            "x",
          }
        }
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"x"}, None{}, ""}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    },
    R.empty_database(),
    Nil{},
    PR.builtin_procedures()
  ) == R.eval_ok{
    QE.cypher_query_result{
      R.empty_database(),
      ["x"],
      [
        PRJ.cypher_projected_row{
          [R.cypher_binding{"x", A.int(1)}],
          [[R.cypher_binding{"x", A.int(1)}]],
          [A.int(1)],
        },
        PRJ.cypher_projected_row{
          [R.cypher_binding{"x", A.int(2)}],
          [[R.cypher_binding{"x", A.int(2)}]],
          [A.int(2)],
        },
      ],
    }
  } : R.CypherEval<QE.CypherQueryResult>}

def unwind_and_return_preserves_values():
  {==}

law update_then_with_sees_updated_binding:
  {QE.eval_query_default(
    A.query_single{
      [
        A.clause_reading{
          A.clause_unwind{
            A.expr_list{[A.expr_literal{A.int(1)}]},
            "x",
          }
        },
        A.clause_updating{
          A.clause_set{
            [
              A.set_variable{
                "y",
                A.expr_binary{
                  A.binary_add{},
                  A.expr_variable{"x"},
                  A.expr_literal{A.int(1)},
                },
              }
            ]
          }
        },
        A.clause_reading{
          A.clause_with{
            A.cypher_projection{
              False{},
              [A.cypher_return_item{A.expr_variable{"y"}, None{}, ""}],
              None{},
              Nil{},
              None{},
              None{},
            }
          }
        },
      ],
      Some{
        A.cypher_projection{
          False{},
          [A.cypher_return_item{A.expr_variable{"y"}, None{}, ""}],
          None{},
          Nil{},
          None{},
          None{},
        }
      },
    },
    R.empty_database(),
    Nil{},
    PR.builtin_procedures()
  ) == R.eval_ok{
    QE.cypher_query_result{
      R.empty_database(),
      ["y"],
      [
        PRJ.cypher_projected_row{
          [R.cypher_binding{"y", A.int(2)}],
          [[R.cypher_binding{"y", A.int(2)}]],
          [A.int(2)],
        },
      ],
    }
  } : R.CypherEval<QE.CypherQueryResult>}

def update_then_with_sees_updated_binding():
  {==}

law create_ids_never_collide_with_database:
  {QE.eval_query_default(
    A.query_single{
      [
        A.clause_updating{
          A.clause_create{
            A.cypher_pattern{
              [A.pattern_part_anonymous{
                A.cypher_pattern_chain{
                  A.cypher_node_pattern{None{}, Nil{}, None{}, None{}},
                  Nil{},
                }
              }]
            }
          }
        }
      ],
      None{},
    },
    R.cypher_database{[A.cypher_node_value{"n0", ["Begin"], Nil{}}], Nil{}},
    Nil{},
    PR.builtin_procedures()
  ) == R.eval_ok{
    QE.cypher_query_result{
      R.cypher_database{
        [A.cypher_node_value{"n0", ["Begin"], Nil{}}, A.cypher_node_value{"n1", Nil{}, Nil{}}],
        Nil{},
      },
      Nil{},
      Nil{},
    }
  } : R.CypherEval<QE.CypherQueryResult>}

def create_ids_never_collide_with_database():
  {==}

# --- Subquery and shortestPath laws (queries as text) ------------------------------

def law_rows(result: QE.CypherQueryResult) -> List<&2, List<&2, A.CypherValue>>:
  R.runtime_list_map(PRJ.CypherProjectedRow, List<&2, A.CypherValue>, QE.projected_row_values, QE.query_result_rows(result))

def law_run_parsed(parsed: P.CypherParse<A.CypherQuery>) -> R.CypherEval<List<&2, List<&2, A.CypherValue>>>:
  match parsed:
    case P.parse_error{message, offset}:
      R.eval_error{R.runtime_parse_error{message, offset}}
    case P.parse_ok{query, _}:
      R.eval_bind(
        QE.CypherQueryResult,
        List<&2, List<&2, A.CypherValue>>,
        QE.eval_query_default(query, R.empty_database(), Nil{}, PR.builtin_procedures()),
        result => R.eval_ok{law_rows(result)}
      )

# the rows of a query run on the empty graph
def law_run(text: String) -> R.CypherEval<List<&2, List<&2, A.CypherValue>>>:
  law_run_parsed(QP.parse_query_text(text))

law call_subquery_joins_rows:
  {[
    law_run("CALL { UNWIND [1, 2] AS x RETURN x } RETURN x"),
    law_run("UNWIND [1, 2] AS i CALL { WITH i RETURN i * 10 AS j } RETURN i, j"),
    law_run("UNWIND [1, 2] AS i CALL { UNWIND [7, 8] AS j RETURN j } RETURN i, j"),
    law_run("CALL { RETURN 1 AS x UNION RETURN 1 AS x } RETURN x"),
    law_run("CALL { RETURN 1 AS x, 2 AS y UNION ALL RETURN 3 AS y, 4 AS x } RETURN x, y")
  ] == [
    R.eval_ok{[[A.int(1)], [A.int(2)]]},
    R.eval_ok{[[A.int(1), A.int(10)], [A.int(2), A.int(20)]]},
    R.eval_ok{[[A.int(1), A.int(7)], [A.int(1), A.int(8)], [A.int(2), A.int(7)], [A.int(2), A.int(8)]]},
    R.eval_ok{[[A.int(1)]]},
    R.eval_ok{[[A.int(1), A.int(2)], [A.int(4), A.int(3)]]}
  ] : List<&2, R.CypherEval<List<&2, List<&2, A.CypherValue>>>>}

def call_subquery_joins_rows():
  {==}

# a unit subquery (no RETURN) runs once per row for its updates; the rows pass through
law unit_subquery_runs_per_row:
  {law_run("UNWIND [1, 2, 3] AS i CALL { CREATE (:N) } WITH count(*) AS rows MATCH (n:N) RETURN rows, count(n) AS nodes")
    == R.eval_ok{[[A.int(3), A.int(3)]]} : R.CypherEval<List<&2, List<&2, A.CypherValue>>>}

def unit_subquery_runs_per_row():
  {==}

# EXISTS { } and COUNT { } in projections and in SET
law subqueries_in_expressions:
  {[
    law_run("RETURN COUNT { UNWIND [1, 2, 3] AS x RETURN x } AS c, EXISTS { UNWIND [] AS x RETURN x } AS e"),
    law_run("UNWIND [1, 2] AS i RETURN i ORDER BY COUNT { UNWIND range(1, i) AS x RETURN x } DESC"),
    law_run("CREATE (n:N) SET n.c = COUNT { MATCH (m:N) RETURN m } RETURN n.c AS c"),
    law_run("CREATE (n:N)-[:R]->(:M) FOREACH (m IN [(n)-->(x) | x] | SET m.seen = true) WITH 1 AS one MATCH (m:M) RETURN m.seen AS s")
  ] == [
    R.eval_ok{[[A.int(3), A.cypher_bool{False{}}]]},
    R.eval_ok{[[A.int(2)], [A.int(1)]]},
    R.eval_ok{[[A.int(1)]]},
    R.eval_ok{[[A.cypher_bool{True{}}]]}
  ] : List<&2, R.CypherEval<List<&2, List<&2, A.CypherValue>>>>}

def subqueries_in_expressions():
  {==}

# shortestPath keeps, per pair of ends, the least path among those passing the WHERE
law shortest_path_after_where:
  {[
    law_run("CREATE (a:A)-[:R]->(:B)-[:R]->(c:C), (a)-[:R]->(c) WITH a MATCH p = shortestPath((a)-[*]->(:C)) RETURN length(p) AS l"),
    law_run("CREATE (a:A)-[:R]->(:B)-[:R]->(c:C), (a)-[:R]->(c) WITH a MATCH p = shortestPath((a)-[*]->(:C)) WHERE length(p) > 1 RETURN length(p) AS l"),
    law_run("CREATE (a:A)-[:R]->(:B)-[:R]->(c:C), (a)-[:R]->(:D)-[:R]->(c) WITH a MATCH p = allShortestPaths((a)-[*]->(:C)) RETURN length(p) AS l")
  ] == [
    R.eval_ok{[[A.int(1)]]},
    R.eval_ok{[[A.int(2)]]},
    R.eval_ok{[[A.int(2)], [A.int(2)]]}
  ] : List<&2, R.CypherEval<List<&2, List<&2, A.CypherValue>>>>}

def shortest_path_after_where():
  {==}
