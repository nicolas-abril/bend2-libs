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

# Public parse/eval entry points for openCypher queries and transaction scripts.

type CypherSessionState is Data:
  cypher_session_state{db: R.CypherDatabase, params: List<&2, R.CypherBinding>}

def parse_query(text: String) -> P.CypherParse<A.CypherQuery>:
  QP.parse_query_text(text)

def parse_script(text: String) -> P.CypherParse<A.CypherScript>:
  SP.parse_script_text(text)

def run_query_parse_with_procedures(
  result: P.CypherParse<A.CypherQuery>,
  db: R.CypherDatabase,
  +params: List<&2, R.CypherBinding>,
  +procedures: List<&2, PE.CypherProcedure>
) -> R.CypherEval<QE.CypherQueryResult>:
  match result:
    case P.parse_error{message, offset}:
      R.eval_error{R.runtime_parse_error{message, offset}}
    case P.parse_ok{+query, _}:
      E.eval_fold(
        Bool,
        R.CypherEval<QE.CypherQueryResult>,
        SEM.check_query(query, params, procedures),
        error => R.eval_error{error},
        ok => QE.eval_query_default(query, db, params, procedures)
      )

def run_query_parse(
  result: P.CypherParse<A.CypherQuery>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<QE.CypherQueryResult>:
  run_query_parse_with_procedures(result, db, params, PE.builtin_procedures())

def run_query_with_procedures(
  text: String,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>,
  procedures: List<&2, PE.CypherProcedure>
) -> R.CypherEval<QE.CypherQueryResult>:
  run_query_parse_with_procedures(parse_query(text), db, params, procedures)

def run_query(
  text: String,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<QE.CypherQueryResult>:
  run_query_parse(parse_query(text), db, params)

def script_query_transform(
  query: A.CypherQuery,
  state: CypherSessionState
) -> R.CypherEval<CypherSessionState>:
  match state:
    case cypher_session_state{db, +params}:
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<CypherSessionState>,
        QE.eval_query_default(query, db, params, PE.builtin_procedures()),
        error => R.eval_error{error},
        result => R.eval_ok{cypher_session_state{QE.query_result_db(result), params}}
      )

def session_database(state: CypherSessionState) -> R.CypherDatabase:
  match state:
    case cypher_session_state{db, _}:
      db

def run_script_parse(
  result: P.CypherParse<A.CypherScript>,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<R.CypherDatabase>:
  match result:
    case P.parse_error{message, offset}:
      R.eval_error{R.runtime_parse_error{message, offset}}
    case P.parse_ok{script, _}:
      E.eval_fold(
        CypherSessionState,
        R.CypherEval<R.CypherDatabase>,
        SE.eval_script(
          ~CypherSessionState,
          ~script_query_transform,
          cypher_session_state{db, params},
          script,
          1073741824n
        ),
        error => R.eval_error{error},
        state => R.eval_ok{session_database(state)}
      )

def run_script(
  text: String,
  db: R.CypherDatabase,
  params: List<&2, R.CypherBinding>
) -> R.CypherEval<R.CypherDatabase>:
  run_script_parse(parse_script(text), db, params)

# --- Laws --------------------------------------------------------------------

law api_runs_query:
  {run_query("RETURN 1 + 2 AS value", R.empty_database(), Nil{}) == R.eval_ok{
    QE.cypher_query_result{
      R.empty_database(),
      ["value"],
      [
        PRJ.cypher_projected_row{
          [R.cypher_binding{"value", A.cypher_integer{3}}],
          [Nil{}],
          [A.cypher_integer{3}],
        },
      ],
    }
  } : R.CypherEval<QE.CypherQueryResult>}

def api_runs_query():
  {==}

law api_reports_parse_error:
  {run_query("MATCH", R.empty_database(), Nil{}) == R.eval_error{
    R.runtime_parse_error{"expected symbol", 5}
  } : R.CypherEval<QE.CypherQueryResult>}

def api_reports_parse_error():
  {==}
