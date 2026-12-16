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
import ./ResultShow.bend as RS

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

# A key written twice: a map literal, CREATE and SET keep the last one, where
# it is written; MATCH requires each (as Neo4j does).

law api_map_literal_keeps_last_key:
  {RS.show_eval_result(Cypher.run_query("RETURN {a: 1, b: 2, a: 3} AS m, {a: 1, a: 2}.a AS v, keys({a: 1, b: 2, a: 3}) AS k", R.empty_database(), Nil{})) == "m | v | k\n[{b: 2, a: 3}, 2, ['b', 'a']]" : String}

def api_map_literal_keeps_last_key():
  {==}

law api_create_keeps_last_key:
  {RS.show_eval_result(Cypher.run_query("CREATE (x:Q {a: 1, a: 2}) RETURN x.a AS v, keys(x) AS k", R.empty_database(), Nil{})) == "v | k\n[2, ['a']]" : String}

def api_create_keeps_last_key():
  {==}

law api_set_keeps_last_key:
  {RS.show_eval_result(Cypher.run_query("CREATE (:B {id: 1}) WITH 1 AS one MATCH (b:B) SET b += {k: 1, k: 5} RETURN b.k AS k", R.empty_database(), Nil{})) == "k\n[5]" : String}

def api_set_keeps_last_key():
  {==}

law api_match_requires_every_key:
  {RS.show_eval_result(Cypher.run_query("CREATE (:B {id: 1}), (:B {id: 2}) WITH 1 AS one MATCH (b:B {id: 1, id: 2}) RETURN count(b) AS c", R.empty_database(), Nil{})) == "c\n[0]" : String}

def api_match_requires_every_key():
  {==}

law api_match_repeated_equal_key:
  {RS.show_eval_result(Cypher.run_query("CREATE (:B {id: 1}), (:B {id: 2}) WITH 1 AS one MATCH (b:B {id: 2, id: 2}) RETURN b.id AS i", R.empty_database(), Nil{})) == "i\n[2]" : String}

def api_match_repeated_equal_key():
  {==}
