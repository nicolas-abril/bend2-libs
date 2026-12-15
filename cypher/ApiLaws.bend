import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Parser.bend as P
import ./QueryParser.bend as QP
import ./QueryEval.bend as QE
import ./ProcedureEval.bend as PE
import ./ProjectionEval.bend as PRJ
import ./ScriptParser.bend as SP
import ./ScriptEval.bend as SE
import ./Semantic.bend as SEM
import ./Api.bend as Cypher

# The laws of Api.bend.

# --- Laws --------------------------------------------------------------------

law api_runs_query:
  {Cypher.run_query("RETURN 1 + 2 AS value", R.empty_database(), Nil{}) == R.eval_ok{
    QE.cypher_query_result{
      R.empty_database(),
      ["value"],
      [
        PRJ.cypher_projected_row{
          [R.cypher_binding{"value", A.int(3)}],
          [Nil{}],
          [A.int(3)],
        },
      ],
    }
  } : R.CypherEval<QE.CypherQueryResult>}

def api_runs_query():
  {==}

law api_reports_parse_error:
  {Cypher.run_query("MATCH", R.empty_database(), Nil{}) == R.eval_error{
    R.runtime_parse_error{"expected symbol", 5}
  } : R.CypherEval<QE.CypherQueryResult>}

def api_reports_parse_error():
  {==}
