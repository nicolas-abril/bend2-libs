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
        Api.run_query("CREATE ({created: date({year: 1984, month: 10, day: 11})})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.created", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.created"], [[A.cypher_date{"1984-10-11"}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [date({year: 1984, month: 10, day: 12})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_date{"1984-10-12"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [date({year: 1984, month: 10, day: 13}), date({year: 1984, month: 10, day: 14}), date({year: 1984, month: 10, day: 15})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_date{"1984-10-13"}, A.cypher_date{"1984-10-14"}, A.cypher_date{"1984-10-15"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({created: localtime({hour: 12})})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.created", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.created"], [[A.cypher_local_time{"12:00"}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [localtime({hour: 13})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_local_time{"13:00"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [localtime({hour: 14}), localtime({hour: 15}), localtime({hour: 16})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_local_time{"14:00"}, A.cypher_local_time{"15:00"}, A.cypher_local_time{"16:00"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({created: time({hour: 12})})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.created", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.created"], [[A.cypher_time{"12:00Z"}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [time({hour: 13})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_time{"13:00Z"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [time({hour: 14}), time({hour: 15}), time({hour: 16})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_time{"14:00Z"}, A.cypher_time{"15:00Z"}, A.cypher_time{"16:00Z"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({created: localdatetime({year: 1912})})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.created", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.created"], [[A.cypher_local_datetime{"1912-01-01T00:00"}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [localdatetime({year: 1913})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_local_datetime{"1913-01-01T00:00"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [localdatetime({year: 1914}), localdatetime({year: 1915}), localdatetime({year: 1916})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_local_datetime{"1914-01-01T00:00"}, A.cypher_local_datetime{"1915-01-01T00:00"}, A.cypher_local_datetime{"1916-01-01T00:00"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({created: datetime({year: 1912})})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.created", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.created"], [[A.cypher_datetime{"1912-01-01T00:00Z"}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [datetime({year: 1913})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_datetime{"1913-01-01T00:00Z"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [datetime({year: 1914}), datetime({year: 1915}), datetime({year: 1916})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_datetime{"1914-01-01T00:00Z"}, A.cypher_datetime{"1915-01-01T00:00Z"}, A.cypher_datetime{"1916-01-01T00:00Z"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({created: duration({seconds: 12})})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.created", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.created"], [[A.cypher_duration{"PT12S"}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [duration({seconds: 13})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_duration{"PT13S"}]}]], False{}))}
        )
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
        Api.run_query("CREATE ({dates: [duration({seconds: 14}), duration({seconds: 15}), duration({seconds: 16})]})", before, []),
        error => R.eval_error{error},
        +result =>
        E.eval_fold(
          QE.CypherQueryResult,
          R.CypherEval<Bool>,
          Api.run_query("MATCH (n)\n      RETURN n.dates", QE.query_result_db(result), []),
          error => R.eval_error{error},
          control_result => R.eval_ok{Bool.and(Bool.and(Tck.tck_result_is_empty(result), Tck.tck_side_effects(before, QE.query_result_db(result), 1, 0, 0, 0, 1, 0, 0, 0)), Tck.tck_result_matches(control_result, ["n.dates"], [[A.cypher_list{[A.cypher_duration{"PT14S"}, A.cypher_duration{"PT15S"}, A.cypher_duration{"PT16S"}]}]], False{}))}
        )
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
        Api.run_query("RETURN date(null) AS t", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["t"], [[A.cypher_null{}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("RETURN localtime(null) AS t", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["t"], [[A.cypher_null{}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("RETURN time(null) AS t", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["t"], [[A.cypher_null{}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("RETURN localdatetime(null) AS t", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["t"], [[A.cypher_null{}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("RETURN datetime(null) AS t", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["t"], [[A.cypher_null{}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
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
        Api.run_query("RETURN duration(null) AS t", before, []),
        error => R.eval_error{error},
        +result => R.eval_ok{Bool.and(Tck.tck_result_matches(result, ["t"], [[A.cypher_null{}]], False{}), Tck.tck_database_equal(before, QE.query_result_db(result)))}
      )
  )

law official_tck_0023:
  {official_tck_0023_check(R.empty_database()) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def official_tck_0023():
  {==}
