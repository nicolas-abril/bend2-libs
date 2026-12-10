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
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH date({year: 1980, month: 12, day: 24}) AS x, date({year: 1984, month: 10, day: 11}) AS d\n      RETURN x > d, x < d, x >= d, x <= d, x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x > d", "x < d", "x >= d", "x <= d", "x = d"], [[A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH date({year: 1984, month: 10, day: 11}) AS x, date({year: 1984, month: 10, day: 11}) AS d\n      RETURN x > d, x < d, x >= d, x <= d, x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x > d", "x < d", "x >= d", "x <= d", "x = d"], [[A.cypher_bool{False{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{True{}}, A.cypher_bool{True{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localtime({hour: 10, minute: 35}) AS x, localtime({hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS d\n      RETURN x > d, x < d, x >= d, x <= d, x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x > d", "x < d", "x >= d", "x <= d", "x = d"], [[A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localtime({hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS x, localtime({hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS d\n      RETURN x > d, x < d, x >= d, x <= d, x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x > d", "x < d", "x >= d", "x <= d", "x = d"], [[A.cypher_bool{False{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{True{}}, A.cypher_bool{True{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH time({hour: 10, minute: 0, timezone: '+01:00'}) AS x, time({hour: 9, minute: 35, second: 14, nanosecond: 645876123, timezone: '+00:00'}) AS d\n      RETURN x > d, x < d, x >= d, x <= d, x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x > d", "x < d", "x >= d", "x <= d", "x = d"], [[A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0004:
  {official_tck_0004_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0004():
  {==}

def official_tck_0005_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH time({hour: 9, minute: 35, second: 14, nanosecond: 645876123, timezone: '+00:00'}) AS x, time({hour: 9, minute: 35, second: 14, nanosecond: 645876123, timezone: '+00:00'}) AS d\n      RETURN x > d, x < d, x >= d, x <= d, x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x > d", "x < d", "x >= d", "x <= d", "x = d"], [[A.cypher_bool{False{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{True{}}, A.cypher_bool{True{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0005:
  {official_tck_0005_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0005():
  {==}

def official_tck_0006_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localdatetime({year: 1980, month: 12, day: 11, hour: 12, minute: 31, second: 14}) AS x, localdatetime({year: 1984, month: 10, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS d\n      RETURN x > d, x < d, x >= d, x <= d, x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x > d", "x < d", "x >= d", "x <= d", "x = d"], [[A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0006:
  {official_tck_0006_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0006():
  {==}

def official_tck_0007_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localdatetime({year: 1984, month: 10, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS x, localdatetime({year: 1984, month: 10, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS d\n      RETURN x > d, x < d, x >= d, x <= d, x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x > d", "x < d", "x >= d", "x <= d", "x = d"], [[A.cypher_bool{False{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{True{}}, A.cypher_bool{True{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0007:
  {official_tck_0007_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0007():
  {==}

def official_tck_0008_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1980, month: 12, day: 11, hour: 12, minute: 31, second: 14, timezone: '+00:00'}) AS x, datetime({year: 1984, month: 10, day: 11, hour: 12, minute: 31, second: 14, timezone: '+05:00'}) AS d\n      RETURN x > d, x < d, x >= d, x <= d, x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x > d", "x < d", "x >= d", "x <= d", "x = d"], [[A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0008:
  {official_tck_0008_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0008():
  {==}

def official_tck_0009_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 10, day: 11, hour: 12, minute: 31, second: 14, timezone: '+05:00'}) AS x, datetime({year: 1984, month: 10, day: 11, hour: 12, minute: 31, second: 14, timezone: '+05:00'}) AS d\n      RETURN x > d, x < d, x >= d, x <= d, x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x > d", "x < d", "x >= d", "x <= d", "x = d"], [[A.cypher_bool{False{}}, A.cypher_bool{False{}}, A.cypher_bool{True{}}, A.cypher_bool{True{}}, A.cypher_bool{True{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0009:
  {official_tck_0009_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0009():
  {==}

def official_tck_0010_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH duration({years: 12, months: 5, days: 14, hours: 16, minutes: 12, seconds: 70}) AS x, date({year: 1984, month: 10, day: 11}) AS d\n      RETURN x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x = d"], [[A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0010:
  {official_tck_0010_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0010():
  {==}

def official_tck_0011_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH duration({years: 12, months: 5, days: 14, hours: 16, minutes: 12, seconds: 70}) AS x, localtime({hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS d\n      RETURN x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x = d"], [[A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0011:
  {official_tck_0011_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0011():
  {==}

def official_tck_0012_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH duration({years: 12, months: 5, days: 14, hours: 16, minutes: 12, seconds: 70}) AS x, time({hour: 9, minute: 35, second: 14, nanosecond: 645876123, timezone: '+00:00'}) AS d\n      RETURN x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x = d"], [[A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0012:
  {official_tck_0012_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0012():
  {==}

def official_tck_0013_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH duration({years: 12, months: 5, days: 14, hours: 16, minutes: 12, seconds: 70}) AS x, localdatetime({year: 1984, month: 10, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS d\n      RETURN x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x = d"], [[A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0013:
  {official_tck_0013_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0013():
  {==}

def official_tck_0014_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH duration({years: 12, months: 5, days: 14, hours: 16, minutes: 12, seconds: 70}) AS x, datetime({year: 1984, month: 10, day: 11, hour: 12, minute: 31, second: 14, timezone: '+05:00'}) AS d\n      RETURN x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x = d"], [[A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0014:
  {official_tck_0014_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0014():
  {==}

def official_tck_0015_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH duration({years: 12, months: 5, days: 14, hours: 16, minutes: 12, seconds: 70}) AS x, duration({years: 12, months: 5, days: 14, hours: 16, minutes: 12, seconds: 70}) AS d\n      RETURN x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x = d"], [[A.cypher_bool{True{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0015:
  {official_tck_0015_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0015():
  {==}

def official_tck_0016_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH duration({years: 12, months: 5, days: 14, hours: 16, minutes: 12, seconds: 70}) AS x, duration({years: 12, months: 5, days: 14, hours: 16, minutes: 13, seconds: 10}) AS d\n      RETURN x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x = d"], [[A.cypher_bool{True{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0016:
  {official_tck_0016_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0016():
  {==}

def official_tck_0017_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH duration({years: 12, months: 5, days: 14, hours: 16, minutes: 12, seconds: 70}) AS x, duration({years: 12, months: 5, days: 13, hours: 40, minutes: 13, seconds: 10}) AS d\n      RETURN x = d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["x = d"], [[A.cypher_bool{False{}}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0017:
  {official_tck_0017_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0017():
  {==}
