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

def official_tck_0075_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(date('1984-10-11'), datetime('2015-07-21T21:40:32.142+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT269781H40M32.142S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0075:
  {official_tck_0075_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0075():
  {==}

def official_tck_0076_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(date('1984-10-11'), localtime('16:30')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT16H30M"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0076:
  {official_tck_0076_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0076():
  {==}

def official_tck_0077_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(date('1984-10-11'), time('16:30+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT16H30M"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0077:
  {official_tck_0077_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0077():
  {==}

def official_tck_0078_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localtime('14:30'), date('2015-06-24')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT-14H-30M"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0078:
  {official_tck_0078_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0078():
  {==}

def official_tck_0079_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localtime('14:30'), localdatetime('2016-07-21T21:45:22.142')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT7H15M22.142S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0079:
  {official_tck_0079_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0079():
  {==}

def official_tck_0080_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localtime('14:30'), datetime('2015-07-21T21:40:32.142+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT7H10M32.142S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0080:
  {official_tck_0080_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0080():
  {==}

def official_tck_0081_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localtime('14:30'), localtime('16:30')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT2H"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0081:
  {official_tck_0081_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0081():
  {==}

def official_tck_0082_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localtime('14:30'), time('16:30+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT2H"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0082:
  {official_tck_0082_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0082():
  {==}

def official_tck_0083_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(time('14:30'), date('2015-06-24')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT-14H-30M"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0083:
  {official_tck_0083_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0083():
  {==}

def official_tck_0084_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(time('14:30'), localdatetime('2016-07-21T21:45:22.142')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT7H15M22.142S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0084:
  {official_tck_0084_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0084():
  {==}

def official_tck_0085_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(time('14:30'), datetime('2015-07-21T21:40:32.142+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT6H10M32.142S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0085:
  {official_tck_0085_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0085():
  {==}

def official_tck_0086_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(time('14:30'), localtime('16:30')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT2H"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0086:
  {official_tck_0086_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0086():
  {==}

def official_tck_0087_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(time('14:30'), time('16:30+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT1H"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0087:
  {official_tck_0087_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0087():
  {==}

def official_tck_0088_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localdatetime('2015-07-21T21:40:32.142'), date('2015-06-24')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT-669H-40M-32.142S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0088:
  {official_tck_0088_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0088():
  {==}

def official_tck_0089_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localdatetime('2015-07-21T21:40:32.142'), localdatetime('2016-07-21T21:45:22.142')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT8784H4M50S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0089:
  {official_tck_0089_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0089():
  {==}

def official_tck_0090_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localdatetime('2015-07-21T21:40:32.142'), datetime('2015-07-21T21:40:32.142+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT0S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0090:
  {official_tck_0090_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0090():
  {==}

def official_tck_0091_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localdatetime('2015-07-21T21:40:32.142'), localtime('16:30')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT-5H-10M-32.142S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0091:
  {official_tck_0091_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0091():
  {==}

def official_tck_0092_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localdatetime('2015-07-21T21:40:32.142'), time('16:30+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT-5H-10M-32.142S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0092:
  {official_tck_0092_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0092():
  {==}

def official_tck_0093_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(datetime('2014-07-21T21:40:36.143+0200'), date('2015-06-24')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT8090H19M23.857S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0093:
  {official_tck_0093_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0093():
  {==}

def official_tck_0094_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(datetime('2014-07-21T21:40:36.143+0200'), localdatetime('2016-07-21T21:45:22.142')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT17544H4M45.999S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0094:
  {official_tck_0094_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0094():
  {==}

def official_tck_0095_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(datetime('2014-07-21T21:40:36.143+0200'), datetime('2015-07-21T21:40:32.142+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT8760H59M55.999S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0095:
  {official_tck_0095_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0095():
  {==}

def official_tck_0096_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(datetime('2014-07-21T21:40:36.143+0200'), localtime('16:30')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT-5H-10M-36.143S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0096:
  {official_tck_0096_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0096():
  {==}

def official_tck_0097_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(datetime('2014-07-21T21:40:36.143+0200'), time('16:30+0100')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"PT-4H-10M-36.143S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0097:
  {official_tck_0097_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0097():
  {==}

def official_tck_0098_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inSeconds(localdatetime('2014-07-21T21:40:36.143'), localdatetime('2014-07-21T21:40:36.142')) AS d", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["d"], [[A.cypher_duration{"PT-0.001S"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0098:
  {official_tck_0098_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0098():
  {==}

def official_tck_0099_check(+db: R.CypherDatabase) -> R.CypherEval<Bool>:
  E.eval_fold(
    R.CypherDatabase,
    R.CypherEval<Bool>,
    R.eval_ok{db},
    error => R.eval_error{error},
    +before =>
      E.eval_fold(
        QE.CypherQueryResult,
        R.CypherEval<Bool>,
        Api.run_query("RETURN duration.inMonths(date('2018-03-11'), date('2016-06-24')) AS duration", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["duration"], [[A.cypher_duration{"P-1Y-8M"}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0099:
  {official_tck_0099_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0099():
  {==}

