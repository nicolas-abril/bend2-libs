import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./QueryEval.bend as Q
import ./ProjectionEval.bend as P
import ./Show.bend as S

# Deterministic text rendering for query conformance reports.

def show_columns_go(columns: List<&2, String>, first: Bool) -> String:
  match columns:
    case Nil{}:
      ""
    case column <> rest:
      +prefix = Bool.pick(String, first, "", " | ")
      prefix ++ column ++ show_columns_go(rest, False{})

def show_columns(columns: List<&2, String>) -> String:
  show_columns_go(columns, True{})

def projected_values(row: P.CypherProjectedRow) -> List<&2, A.CypherValue>:
  match row:
    case P.cypher_projected_row{_, _, values}:
      values

def show_rows_go(
  rows: List<&2, P.CypherProjectedRow>,
  first: Bool
) -> String:
  match rows:
    case Nil{}:
      ""
    case row <> rest:
      +prefix = Bool.pick(String, first, "", "\n")
      prefix ++ S.show_values(projected_values(row)) ++ show_rows_go(rest, False{})

def show_query_result(result: Q.CypherQueryResult) -> String:
  match result:
    case Q.cypher_query_result{_, columns, rows}:
      show_columns(columns) ++ "\n" ++ show_rows_go(rows, True{})

def show_eval_result(result: R.CypherEval<Q.CypherQueryResult>) -> String:
  match result:
    case R.eval_ok{value}:
      show_query_result(value)
    case R.eval_error{_}:
      "ERROR"

# --- Laws --------------------------------------------------------------------

law shows_empty_query_result:
  {show_query_result(Q.cypher_query_result{
    R.empty_database(),
    Nil{},
    Nil{},
  }) == "\n" : String}

def shows_empty_query_result():
  {==}

law shows_query_rows:
  {show_query_result(Q.cypher_query_result{
    R.empty_database(),
    ["x"],
    [P.cypher_projected_row{Nil{}, [Nil{}], [A.cypher_integer{1}]}],
  }) == "x\n[1]" : String}

def shows_query_rows():
  {==}
