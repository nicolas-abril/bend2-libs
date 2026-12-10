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

def official_tck_0045_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inMonths(localdatetime('2015-07-21T21:40:32.142'), localtime('16:30')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT0S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0045:
  {official_tck_0045_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0045():
  {==}

def official_tck_0046_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inMonths(localdatetime('2015-07-21T21:40:32.142'), time('16:30+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT0S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0046:
  {official_tck_0046_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0046():
  {==}

def official_tck_0047_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inMonths(datetime('2014-07-21T21:40:36.143+0200'), date('2015-06-24')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"P11M"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0047:
  {official_tck_0047_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0047():
  {==}

def official_tck_0048_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inMonths(datetime('2014-07-21T21:40:36.143+0200'), localdatetime('2016-07-21T21:45:22.142')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"P2Y"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0048:
  {official_tck_0048_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0048():
  {==}

def official_tck_0049_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inMonths(datetime('2014-07-21T21:40:36.143+0200'), datetime('2015-07-21T21:40:32.142+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"P1Y"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0049:
  {official_tck_0049_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0049():
  {==}

