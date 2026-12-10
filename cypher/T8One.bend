# Generated from the official openCypher TCK.
# Upstream commit: 677cbafabb8c3c5eed458fd3b1ec0daec8d67d23
# Do not edit by hand; run cypher/tools/tck.py.

import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Api.bend as Api
import ./QueryEval.bend as QE
import ./ProcedureEval.bend as PR
import ./TckSupport.bend as Tck

def official_tck_0000_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    Api.run_script("CREATE (:Duration {dur: duration({years: 12, months: 5, days: 14, hours: 16, minutes: 12, seconds: 70, nanoseconds: 2})})", db, []),
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH date({year: 1984, month: 10, day: 11}) AS x\n      MATCH (d:Duration)\n      RETURN x + d.dur AS sum, x - d.dur AS diff", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["sum", "diff"], [[A.cypher_date{"1997-03-25"}, A.cypher_date{"1972-04-27"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0000:
  {official_tck_0000_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0000():
  {==}

