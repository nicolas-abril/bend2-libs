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
    Api.run_script("CREATE (:Val {date: date({year: 1984, month: 10, day: 11})})", db, []),
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("MATCH (v:Val)\n      WITH v.date AS d\n      RETURN d.year, d.quarter, d.month, d.week, d.weekYear, d.day, d.ordinalDay, d.weekDay, d.dayOfQuarter", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["d.year", "d.quarter", "d.month", "d.week", "d.weekYear", "d.day", "d.ordinalDay", "d.weekDay", "d.dayOfQuarter"], [[A.cypher_integer{1984}, A.cypher_integer{4}, A.cypher_integer{10}, A.cypher_integer{41}, A.cypher_integer{1984}, A.cypher_integer{11}, A.cypher_integer{285}, A.cypher_integer{4}, A.cypher_integer{11}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0000:
  {official_tck_0000_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0000():
  {==}

def official_tck_0001_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    Api.run_script("CREATE (:Val {date: date({year: 1984, month: 1, day: 1})})", db, []),
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("MATCH (v:Val)\n      WITH v.date AS d\n      RETURN d.year, d.weekYear, d.week, d.weekDay", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["d.year", "d.weekYear", "d.week", "d.weekDay"], [[A.cypher_integer{1984}, A.cypher_integer{1983}, A.cypher_integer{52}, A.cypher_integer{7}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0001:
  {official_tck_0001_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0001():
  {==}

def official_tck_0002_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    Api.run_script("CREATE (:Val {date: localtime({hour: 12, minute: 31, second: 14, nanosecond: 645876123})})", db, []),
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("MATCH (v:Val)\n      WITH v.date AS d\n      RETURN d.hour, d.minute, d.second, d.millisecond, d.microsecond, d.nanosecond", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["d.hour", "d.minute", "d.second", "d.millisecond", "d.microsecond", "d.nanosecond"], [[A.cypher_integer{12}, A.cypher_integer{31}, A.cypher_integer{14}, A.cypher_integer{645}, A.cypher_integer{645876}, A.cypher_integer{645876123}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0002:
  {official_tck_0002_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0002():
  {==}

def official_tck_0003_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    Api.run_script("CREATE (:Val {date: time({hour: 12, minute: 31, second: 14, nanosecond: 645876123, timezone: '+01:00'})})", db, []),
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("MATCH (v:Val)\n      WITH v.date AS d\n      RETURN d.hour, d.minute, d.second, d.millisecond, d.microsecond, d.nanosecond, d.timezone, d.offset, d.offsetMinutes, d.offsetSeconds", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["d.hour", "d.minute", "d.second", "d.millisecond", "d.microsecond", "d.nanosecond", "d.timezone", "d.offset", "d.offsetMinutes", "d.offsetSeconds"], [[A.cypher_integer{12}, A.cypher_integer{31}, A.cypher_integer{14}, A.cypher_integer{645}, A.cypher_integer{645876}, A.cypher_integer{645876123}, A.cypher_string{"+01:00"}, A.cypher_string{"+01:00"}, A.cypher_integer{60}, A.cypher_integer{3600}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0003:
  {official_tck_0003_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0003():
  {==}

def official_tck_0004_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    Api.run_script("CREATE (:Val {date: localdatetime({year: 1984, month: 11, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123})})", db, []),
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("MATCH (v:Val)\n      WITH v.date AS d\n      RETURN d.year, d.quarter, d.month, d.week, d.weekYear, d.day, d.ordinalDay, d.weekDay, d.dayOfQuarter,\n             d.hour, d.minute, d.second, d.millisecond, d.microsecond, d.nanosecond", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["d.year", "d.quarter", "d.month", "d.week", "d.weekYear", "d.day", "d.ordinalDay", "d.weekDay", "d.dayOfQuarter", "d.hour", "d.minute", "d.second", "d.millisecond", "d.microsecond", "d.nanosecond"], [[A.cypher_integer{1984}, A.cypher_integer{4}, A.cypher_integer{11}, A.cypher_integer{45}, A.cypher_integer{1984}, A.cypher_integer{11}, A.cypher_integer{316}, A.cypher_integer{7}, A.cypher_integer{42}, A.cypher_integer{12}, A.cypher_integer{31}, A.cypher_integer{14}, A.cypher_integer{645}, A.cypher_integer{645876}, A.cypher_integer{645876123}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0004:
  {official_tck_0004_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0004():
  {==}
