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
        Api.run_query("WITH date({year: 1984, month: 11, day: 11}) AS other\n      RETURN date(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-11-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH date({year: 1984, month: 11, day: 11}) AS other\n      RETURN date({date: other}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-11-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH date({year: 1984, month: 11, day: 11}) AS other\n      RETURN date({date: other, year: 28}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"0028-11-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH date({year: 1984, month: 11, day: 11}) AS other\n      RETURN date({date: other, day: 28}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-11-28"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH date({year: 1984, month: 11, day: 11}) AS other\n      RETURN date({date: other, week: 1}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-01-08"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH date({year: 1984, month: 11, day: 11}) AS other\n      RETURN date({date: other, ordinalDay: 28}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-01-28"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH date({year: 1984, month: 11, day: 11}) AS other\n      RETURN date({date: other, quarter: 3}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-08-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH localdatetime({year: 1984, month: 11, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS other\n      RETURN date(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-11-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH localdatetime({year: 1984, month: 11, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS other\n      RETURN date({date: other}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-11-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH localdatetime({year: 1984, month: 11, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS other\n      RETURN date({date: other, year: 28}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"0028-11-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH localdatetime({year: 1984, month: 11, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS other\n      RETURN date({date: other, day: 28}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-11-28"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH localdatetime({year: 1984, month: 11, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS other\n      RETURN date({date: other, week: 1}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-01-08"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH localdatetime({year: 1984, month: 11, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS other\n      RETURN date({date: other, ordinalDay: 28}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-01-28"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH localdatetime({year: 1984, month: 11, day: 11, hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS other\n      RETURN date({date: other, quarter: 3}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-08-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH datetime({year: 1984, month: 11, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN date(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-11-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH datetime({year: 1984, month: 11, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN date({date: other}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-11-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH datetime({year: 1984, month: 11, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN date({date: other, year: 28}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"0028-11-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("WITH datetime({year: 1984, month: 11, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN date({date: other, day: 28}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-11-28"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0017:
  {official_tck_0017_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0017():
  {==}

def official_tck_0018_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 11, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN date({date: other, week: 1}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-01-08"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0018:
  {official_tck_0018_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0018():
  {==}

def official_tck_0019_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 11, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN date({date: other, ordinalDay: 28}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-01-28"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0019:
  {official_tck_0019_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0019():
  {==}

def official_tck_0020_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 11, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN date({date: other, quarter: 3}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_date{"1984-08-11"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0020:
  {official_tck_0020_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0020():
  {==}

def official_tck_0021_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localtime({hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS other\n      RETURN localtime(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_time{"12:31:14.645876123"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0021:
  {official_tck_0021_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0021():
  {==}

def official_tck_0022_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH time({hour: 12, minute: 31, second: 14, microsecond: 645876, timezone: '+01:00'}) AS other\n      RETURN localtime(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_time{"12:31:14.645876"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0022:
  {official_tck_0022_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0022():
  {==}

def official_tck_0023_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localdatetime({year: 1984, week: 10, dayOfWeek: 3, hour: 12, minute: 31, second: 14, millisecond: 645}) AS other\n      RETURN localtime(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_time{"12:31:14.645"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0023:
  {official_tck_0023_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0023():
  {==}

def official_tck_0024_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 10, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN localtime(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_time{"12:00"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0024:
  {official_tck_0024_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0024():
  {==}

def official_tck_0025_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localtime({hour: 12, minute: 31, second: 14, nanosecond: 645876123}) AS other\n      RETURN time(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_time{"12:31:14.645876123Z"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0025:
  {official_tck_0025_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0025():
  {==}

def official_tck_0026_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH time({hour: 12, minute: 31, second: 14, microsecond: 645876, timezone: '+01:00'}) AS other\n      RETURN time(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_time{"12:31:14.645876+01:00"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0026:
  {official_tck_0026_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0026():
  {==}

def official_tck_0027_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localdatetime({year: 1984, week: 10, dayOfWeek: 3, hour: 12, minute: 31, second: 14, millisecond: 645}) AS other\n      RETURN time(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_time{"12:31:14.645Z"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0027:
  {official_tck_0027_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0027():
  {==}

def official_tck_0028_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH date({year: 1984, month: 10, day: 11}) AS other\n      RETURN localdatetime({date: other, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_datetime{"1984-10-11T10:10:10"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0028:
  {official_tck_0028_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0028():
  {==}

def official_tck_0029_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH date({year: 1984, month: 10, day: 11}) AS other\n      RETURN localdatetime({date: other, day: 28, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_datetime{"1984-10-28T10:10:10"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0029:
  {official_tck_0029_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0029():
  {==}

def official_tck_0030_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localdatetime({year: 1984, week: 10, dayOfWeek: 3, hour: 12, minute: 31, second: 14, millisecond: 645}) AS other\n      RETURN localdatetime({date: other, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_datetime{"1984-03-07T10:10:10"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0030:
  {official_tck_0030_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0030():
  {==}

def official_tck_0031_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localdatetime({year: 1984, week: 10, dayOfWeek: 3, hour: 12, minute: 31, second: 14, millisecond: 645}) AS other\n      RETURN localdatetime({date: other, day: 28, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_datetime{"1984-03-28T10:10:10"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0031:
  {official_tck_0031_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0031():
  {==}

def official_tck_0032_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 10, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN localdatetime({date: other, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_datetime{"1984-10-11T10:10:10"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0032:
  {official_tck_0032_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0032():
  {==}

def official_tck_0033_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 10, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN localdatetime({date: other, day: 28, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_datetime{"1984-10-28T10:10:10"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0033:
  {official_tck_0033_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0033():
  {==}

def official_tck_0034_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localdatetime({year: 1984, week: 10, dayOfWeek: 3, hour: 12, minute: 31, second: 14, millisecond: 645}) AS other\n      RETURN localdatetime(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_datetime{"1984-03-07T12:31:14.645"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0034:
  {official_tck_0034_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0034():
  {==}

def official_tck_0035_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 10, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN localdatetime(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_local_datetime{"1984-10-11T12:00"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0035:
  {official_tck_0035_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0035():
  {==}

def official_tck_0036_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH date({year: 1984, month: 10, day: 11}) AS other\n      RETURN datetime({date: other, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_datetime{"1984-10-11T10:10:10Z"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0036:
  {official_tck_0036_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0036():
  {==}

def official_tck_0037_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH date({year: 1984, month: 10, day: 11}) AS other\n      RETURN datetime({date: other, hour: 10, minute: 10, second: 10, timezone: '+05:00'}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_datetime{"1984-10-11T10:10:10+05:00"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0037:
  {official_tck_0037_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0037():
  {==}

def official_tck_0038_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH date({year: 1984, month: 10, day: 11}) AS other\n      RETURN datetime({date: other, day: 28, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_datetime{"1984-10-28T10:10:10Z"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0038:
  {official_tck_0038_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0038():
  {==}

def official_tck_0039_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localdatetime({year: 1984, week: 10, dayOfWeek: 3, hour: 12, minute: 31, second: 14, millisecond: 645}) AS other\n      RETURN datetime({date: other, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_datetime{"1984-03-07T10:10:10Z"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0039:
  {official_tck_0039_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0039():
  {==}

def official_tck_0040_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localdatetime({year: 1984, week: 10, dayOfWeek: 3, hour: 12, minute: 31, second: 14, millisecond: 645}) AS other\n      RETURN datetime({date: other, hour: 10, minute: 10, second: 10, timezone: '+05:00'}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_datetime{"1984-03-07T10:10:10+05:00"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0040:
  {official_tck_0040_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0040():
  {==}

def official_tck_0041_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH localdatetime({year: 1984, week: 10, dayOfWeek: 3, hour: 12, minute: 31, second: 14, millisecond: 645}) AS other\n      RETURN datetime({date: other, day: 28, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_datetime{"1984-03-28T10:10:10Z"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0041:
  {official_tck_0041_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0041():
  {==}

def official_tck_0042_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 10, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN datetime({date: other, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_datetime{"1984-10-11T10:10:10Z"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0042:
  {official_tck_0042_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0042():
  {==}

def official_tck_0043_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 10, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN datetime({date: other, hour: 10, minute: 10, second: 10, timezone: '+05:00'}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_datetime{"1984-10-11T10:10:10+05:00"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0043:
  {official_tck_0043_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0043():
  {==}

def official_tck_0044_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("WITH datetime({year: 1984, month: 10, day: 11, hour: 12, timezone: '+01:00'}) AS other\n      RETURN datetime({date: other, day: 28, hour: 10, minute: 10, second: 10}) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_datetime{"1984-10-28T10:10:10Z"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0044:
  {official_tck_0044_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0044():
  {==}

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
        Api.run_query("WITH localdatetime({year: 1984, week: 10, dayOfWeek: 3, hour: 12, minute: 31, second: 14, millisecond: 645}) AS other\n      RETURN datetime(other) AS result", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["result"], [[A.cypher_datetime{"1984-03-07T12:31:14.645Z"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0045:
  {official_tck_0045_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0045():
  {==}
