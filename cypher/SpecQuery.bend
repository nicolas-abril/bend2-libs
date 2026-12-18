# The meaning of a whole query, as a relation: what a right answer to it is.
# The one law about the implementation (SpecLaws.run_right) says that what
# run gives is right by this file, for every query, graph and parameters.
# Every other law (expressions, MATCH, typing) is a step of that proof.
#
# A clause is a relation between what comes in (the graph, the rows) and what
# comes out (the graph, the rows, or a runtime error); a query chains its
# clauses, then projects. Where a relation is still `?TODO`, the meaning of
# that clause is not written yet: the top law is stated, and open, until it is.
#
# Sources as in Spec.bend: the TCK first, then the grammar and openCypher 9,
# then Francis et al. (section 6: queries and clauses).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Outcome.bend as O
import ./Formal.bend as F
import ./Spec.bend as S
import ./ProcedureEval.bend as PR
import ./QueryEval.bend as QE
import ./Semantic.bend as SEM
import ./ProjectionEval.bend as PRJ
import ./SpecValid.bend as SV

# --- What a query gives ----------------------------------------------------------

# a table: the columns, and a row of values for each result (a bag: the order
# counts only where ORDER BY fixes it)
type Table is Data:
  table{columns: List<&2, String>, rows: List<&2, List<&2, A.CypherValue>>}

type Answer is Data:
  # the graph after the query (updates), and its table
  answered{db: R.CypherDatabase, result: Table}
  # a runtime error of this category (TCK names)
  failed{category: String}
  # refused before running: the query is not valid (the TCK's compile-time
  # errors, by the rule it breaks)
  refused{category: String}

# what a clause hands on: the graph and the rows, or the error it stopped at
type Step is Data:
  goes{db: R.CypherDatabase, rows: List<&2, S.Row()>}
  stops{category: String}

# --- Validity ----------------------------------------------------------------------

# the query breaks no rule: every name it reads is bound, every expression
# typed, every clause in an allowed place (SpecValid.bend: SpecStatic's rules
# extended to clauses and queries)
def Valid(+q: A.CypherQuery, +params: List<&2, String>, +procedures: List<&2, PR.CypherProcedure>) -> Type:
  SV.Valid(q, params, procedures)

# --- Clauses -----------------------------------------------------------------------

# MATCH, OPTIONAL MATCH, MANDATORY MATCH with their WHERE: each incoming row
# gives the rows of its matches (Spec.Matches) the WHERE keeps
def MatchClause(c: A.CypherReadingClause, db: R.CypherDatabase, p: S.Row(), rows: List<&2, S.Row()>, out: Step) -> Type:
  ?TODO

# UNWIND e AS x: each row gives one row per item of e's list
def UnwindClause(e: A.CypherExpr, x: String, db: R.CypherDatabase, p: S.Row(), rows: List<&2, S.Row()>, out: Step) -> Type:
  ?TODO

# WITH and RETURN: items (with grouping and aggregation), DISTINCT, ORDER BY,
# SKIP, LIMIT, then WITH's WHERE (ProjectionEvalLaws.projection_where_filters_last)
def Projection(pr: A.CypherProjection, db: R.CypherDatabase, p: S.Row(), rows: List<&2, S.Row()>, columns: List<&2, String>, out: Step) -> Type:
  ?TODO

# CALL proc(...) YIELD ..., and CALL { subquery }
def CallClause(c: A.CypherReadingClause, db: R.CypherDatabase, p: S.Row(), procedures: List<&2, PR.CypherProcedure>, rows: List<&2, S.Row()>, out: Step) -> Type:
  ?TODO

# CREATE, MERGE, SET, REMOVE, DELETE, FOREACH: the graph after, and the rows
def UpdateClause(c: A.CypherUpdatingClause, db: R.CypherDatabase, p: S.Row(), rows: List<&2, S.Row()>, out: Step) -> Type:
  ?TODO

def ReadingClause(c: A.CypherReadingClause, db: R.CypherDatabase, p: S.Row(), procedures: List<&2, PR.CypherProcedure>, rows: List<&2, S.Row()>, out: Step) -> Type:
  match c:
    case A.clause_match{optional, pattern, where_expr}:
      MatchClause(A.clause_match{optional, pattern, where_expr}, db, p, rows, out)
    case A.clause_mandatory_match{pattern, where_expr}:
      MatchClause(A.clause_mandatory_match{pattern, where_expr}, db, p, rows, out)
    case A.clause_unwind{e, x}:
      UnwindClause(e, x, db, p, rows, out)
    case A.clause_with{pr}:
      Projection(pr, db, p, rows, Nil{}, out)
    case A.clause_call{call}:
      CallClause(A.clause_call{call}, db, p, procedures, rows, out)
    case A.clause_subquery{tokens}:
      CallClause(A.clause_subquery{tokens}, db, p, procedures, rows, out)

def Clause(c: A.CypherQueryClause, db: R.CypherDatabase, p: S.Row(), procedures: List<&2, PR.CypherProcedure>, rows: List<&2, S.Row()>, out: Step) -> Type:
  match c:
    case A.clause_reading{rc}:
      ReadingClause(rc, db, p, procedures, rows, out)
    case A.clause_updating{uc}:
      UpdateClause(uc, db, p, rows, out)

# clauses in order: each takes what the one before handed on; an error stops
# the query ([[C Q]](T) = [[Q]]([[C]](T)), Francis et al. 6.2)
type Clauses<-cs: List<&2, A.CypherQueryClause>, -db: R.CypherDatabase, -p: S.Row(), -procedures: List<&2, PR.CypherProcedure>, -rows: List<&2, S.Row()>, -out: Step> is Type:
  NoMore{hc: {cs == [] : List<&2, A.CypherQueryClause>}, ho: {out == goes{db, rows} : Step}}
  StopsAt{c: A.CypherQueryClause, more: List<&2, A.CypherQueryClause>, hc: {cs == c <> more : List<&2, A.CypherQueryClause>}, category: String, h: Clause(c, db, p, procedures, rows, stops{category}), ho: {out == stops{category} : Step}}
  GoesOn{c: A.CypherQueryClause, more: List<&2, A.CypherQueryClause>, hc: {cs == c <> more : List<&2, A.CypherQueryClause>}, db1: R.CypherDatabase, rows1: List<&2, S.Row()>, h: Clause(c, db, p, procedures, rows, goes{db1, rows1}), k: Clauses<more, db1, p, procedures, rows1, out>}

# --- Queries -----------------------------------------------------------------------

# a single query: its clauses from one empty row, then its RETURN (a query
# without RETURN, ending in an update, gives no columns and no rows)
def Returned(pr: Maybe<&2, A.CypherProjection>, s: Step, p: S.Row(), a: Answer) -> Type:
  ?TODO

# UNION ALL: the rows of each branch, one after the other; UNION: the same
# without duplicate rows (Francis et al. 6.2); the branches' columns agree
def Union(branches: List<&2, A.CypherQuery>, all: Bool, db: R.CypherDatabase, p: S.Row(), procedures: List<&2, PR.CypherProcedure>, a: Answer) -> Type:
  ?TODO

def Means(q: A.CypherQuery, db: R.CypherDatabase, p: S.Row(), procedures: List<&2, PR.CypherProcedure>, a: Answer) -> Type:
  match q:
    case A.query_single{cs, pr}:
      Sigma<&1, &1, Step, s => Clauses<cs, db, p, procedures, [[]], s> & Returned(pr, s, p, a)>
    case A.query_union{branches, all}:
      Union(branches, all, db, p, procedures, a)

def names(p: S.Row()) -> List<&2, String>:
  match p:
    case Nil{}:
      Nil{}
    case R.cypher_binding{n, _} <> rest:
      n <> names(rest)

# --- A right answer ------------------------------------------------------------------

# valid: the answer is one the query means; not valid: it is refused
def Right(q: A.CypherQuery, db: R.CypherDatabase, p: S.Row(), procedures: List<&2, PR.CypherProcedure>, a: Answer) -> Type:
  Either<&1, &1, Valid(q, names(p), procedures) & Means(q, db, p, procedures, a), (Valid(q, names(p), procedures) -> Empty) & Sigma<&2, &1, String, c => {a == refused{c} : Answer}>>

# --- What the implementation answers ---------------------------------------------------
# run is Api.run_query_parse_with_procedures after a successful parse: the
# checker first, then the evaluator.

def values_of(rows: List<&2, PRJ.CypherProjectedRow>) -> List<&2, List<&2, A.CypherValue>>:
  match rows:
    case Nil{}:
      Nil{}
    case r <> rest:
      QE.projected_row_values(r) <> values_of(rest)

def answer_of(r: R.CypherEval<QE.CypherQueryResult>) -> Answer:
  match r:
    case R.eval_error{e}:
      failed{R.error_category(e)}
    case R.eval_ok{QE.cypher_query_result{db, columns, rows}}:
      answered{db, table{columns, values_of(rows)}}

def run_checked(checked: R.CypherEval<Bool>, +q: A.CypherQuery, +db: R.CypherDatabase, +p: S.Row(), +procedures: List<&2, PR.CypherProcedure>) -> Answer:
  match checked:
    case R.eval_error{e}:
      refused{R.error_category(e)}
    case R.eval_ok{_}:
      answer_of(QE.eval_query_default(q, db, p, procedures))

def run(+q: A.CypherQuery, +db: R.CypherDatabase, +p: S.Row(), +procedures: List<&2, PR.CypherProcedure>) -> Answer:
  run_checked(SEM.check_query(q, p, procedures), q, db, p, procedures)
