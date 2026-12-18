# The open steps of SpecRunProof: what the proof of SpecLaws.run_right (a
# valid query's answer is one it means) rests on and does not prove yet. Each
# is a law about one part of the evaluator, split as the evaluator is split
# (QueryEval.eval_query): one law for each kind of clause (its step from the
# graph and rows it starts from is related by SpecQuery.Clause to what it hands
# on), the RETURN, UNION, the row cap of an UNWIND before a WITH ... LIMIT; and
# the checker deciding validity (theirs: the validity round proves those two).
# Nothing here is claimed: a law is open until a proof replaces it.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Spec.bend as S
import ./SpecQuery.bend as Q
import ./QueryEval.bend as QE
import ./ProjectionEval.bend as PRJ
import ./ProcedureEval.bend as PR
import ./ExtendedParser.bend as XP
import ./Semantic.bend as SEM
import ./Tokens.bend as T

def Rows() -> Data:
  List<&2, S.Row()>

def CS() -> Data:
  List<&2, A.CypherQueryClause>

def Procs() -> Data:
  List<&2, PR.CypherProcedure>

def ST() -> Data:
  R.CypherEval<QE.CypherQueryState>

def OUT() -> Data:
  R.CypherEval<QE.CypherClausesOut>

# --- What the evaluator hands on, as a SpecQuery.Step --------------------------------

def rows_step(+db: R.CypherDatabase, r: R.CypherEval<Rows()>) -> Q.Step:
  match r:
    case R.eval_error{e}:
      Q.stops{R.error_category(e)}
    case R.eval_ok{rows}:
      Q.goes{db, rows}

def state_step(r: ST()) -> Q.Step:
  match r:
    case R.eval_error{e}:
      Q.stops{R.error_category(e)}
    case R.eval_ok{QE.cypher_query_state{db, rows}}:
      Q.goes{db, rows}

def out_step(r: OUT()) -> Q.Step:
  match r:
    case R.eval_error{e}:
      Q.stops{R.error_category(e)}
    case R.eval_ok{QE.clauses_out{QE.cypher_query_state{db, rows}, _}}:
      Q.goes{db, rows}

def envs(rows: List<&2, PRJ.CypherProjectedRow>) -> Rows():
  R.runtime_list_map(PRJ.CypherProjectedRow, List<&2, R.CypherBinding>, QE.projected_row_env, rows)

def with_of(+db: R.CypherDatabase, r: R.CypherEval<PRJ.CypherProjectionResult>) -> Q.Step:
  match r:
    case R.eval_error{e}:
      Q.stops{R.error_category(e)}
    case R.eval_ok{PRJ.cypher_projection_result{_, rows}}:
      Q.goes{db, envs(rows)}

# --- Where a clause runs ------------------------------------------------------------------
# The rows and graph a clause starts from are those the evaluator reached by
# the clauses before it, run one at a time from the graph db0 and one empty
# row (each alone: no row cap), with the fresh id nid and the names scope in
# scope. A plain equation (Data): the step laws may use it, and the proof
# extends it one clause at a time.

def GO1(+c: A.CypherQueryClause, +db: R.CypherDatabase, +rows: Rows(), +nid: U32, +p: S.Row(), +procs: Procs()) -> OUT():
  QE.eval_query_clauses_go(~QE.subquery_hook_5, [c], QE.cypher_query_state{db, rows}, nid, p, procs)

type Ran<-pre: CS(), -db0: R.CypherDatabase, -p: S.Row(), -procs: Procs(), -scope: List<&2, String>, -db: R.CypherDatabase, -rows: Rows(), -nid: U32> is Data:
  ran_start{hp: {pre == [] : CS()}, hs: {scope == [] : List<&2, String>}, hd: {db == db0 : R.CypherDatabase}, hr: {rows == [[]] : Rows()}, hn: {nid == R.database_fresh_id(db0) : U32}}
  ran_after{pre0: CS(), c: A.CypherQueryClause, hp: {pre == List.append(&2, A.CypherQueryClause, pre0, [c]) : CS()}, scope0: List<&2, String>, db1: R.CypherDatabase, rows1: Rows(), nid1: U32, k: Ran<pre0, db0, p, procs, scope0, db1, rows1, nid1>, hs: {scope == Q.scope_after(c, scope0) : List<&2, String>}, h: {GO1(c, db1, rows1, nid1, p, procs) == R.eval_ok{QE.clauses_out{QE.cypher_query_state{db, rows}, nid}} : OUT()}}

# the clause c of a valid query (pre, c, more, then pr) runs at scope, db,
# rows and nid, which pre reached from a graph
def At(+pre: CS(), +c: A.CypherQueryClause, +more: CS(), pr: Maybe<&2, A.CypherProjection>, +db0: R.CypherDatabase, +p: S.Row(), +procs: Procs(), +scope: List<&2, String>, +db: R.CypherDatabase, +rows: Rows(), +nid: U32) -> Type:
  {S.graph_ok(db0) == True{} : Bool} & Q.Valid(A.query_single{List.append(&2, A.CypherQueryClause, pre, c <> more), pr}, Q.names(p), procs) & Ran<pre, db0, p, procs, scope, db, rows, nid>

# --- The checker (the validity round's) -----------------------------------------------------

def CheckedValid() -> Type:
  @q: A.CypherQuery -> @p: S.Row() -> @procs: Procs() -> @b: Bool -> @h: ({SEM.check_query(q, p, procs) == R.eval_ok{b} : R.CypherEval<Bool>}) -> Q.Valid(q, Q.names(p), procs)

law checked_valid:
  CheckedValid()

def RefusedInvalid() -> Type:
  @q: A.CypherQuery -> @p: S.Row() -> @procs: Procs() -> @e: R.CypherRuntimeError -> @h: ({SEM.check_query(q, p, procs) == R.eval_error{e} : R.CypherEval<Bool>}) -> Q.Valid(q, Q.names(p), procs) -> Empty

law refused_invalid:
  RefusedInvalid()

def ValidBranch(b: A.CypherQuery, +names: List<&2, String>, +procs: Procs()) -> Type:
  match b:
    case A.query_single{cs, pr}:
      Q.Valid(A.query_single{cs, pr}, names, procs)
    case A.query_union{_, _}:
      Empty

# a branch of a valid UNION is a valid single query
def BranchValid() -> Type:
  @bs: List<&2, A.CypherQuery> -> @all: Bool -> @b: A.CypherQuery -> @p: S.Row() -> @procs: Procs() -> @hv: Q.Valid(A.query_union{bs, all}, Q.names(p), procs) -> @hb: S.In(A.CypherQuery, b, bs) -> ValidBranch(b, Q.names(p), procs)

law valid_branch:
  BranchValid()

# --- One law for each kind of clause ----------------------------------------------------------

# MATCH and OPTIONAL MATCH (SpecLaws.match_right is the step for each row)
def MatchStep() -> Type:
  @pre: CS() -> @more: CS() -> @pr: Maybe<&2, A.CypherProjection> -> @db0: R.CypherDatabase -> @p: S.Row() -> @procs: Procs() -> @scope: List<&2, String> -> @db: R.CypherDatabase -> @rows: Rows() -> @optional: Bool -> @pattern: A.CypherPattern -> @w: Maybe<&2, A.CypherExpr> -> @nid: U32 -> @at: At(pre, A.clause_reading{A.clause_match{optional, pattern, w}}, more, pr, db0, p, procs, scope, db, rows, nid) -> Q.MatchClause(pattern, w, optional, False{}, db, p, rows, rows_step(db, QE.match_rows_where_go(~QE.subquery_hook_5, pattern, w, rows, optional, False{}, db, p, Nil{})))

law match_step:
  MatchStep()

def MandatoryStep() -> Type:
  @pre: CS() -> @more: CS() -> @pr: Maybe<&2, A.CypherProjection> -> @db0: R.CypherDatabase -> @p: S.Row() -> @procs: Procs() -> @scope: List<&2, String> -> @db: R.CypherDatabase -> @rows: Rows() -> @pattern: A.CypherPattern -> @w: Maybe<&2, A.CypherExpr> -> @nid: U32 -> @at: At(pre, A.clause_reading{A.clause_mandatory_match{pattern, w}}, more, pr, db0, p, procs, scope, db, rows, nid) -> Q.MatchClause(pattern, w, False{}, True{}, db, p, rows, rows_step(db, QE.match_rows_where_go(~QE.subquery_hook_5, pattern, w, rows, False{}, True{}, db, p, Nil{})))

law mandatory_step:
  MandatoryStep()

def UnwindStep() -> Type:
  @pre: CS() -> @more: CS() -> @pr: Maybe<&2, A.CypherProjection> -> @db0: R.CypherDatabase -> @p: S.Row() -> @procs: Procs() -> @scope: List<&2, String> -> @db: R.CypherDatabase -> @rows: Rows() -> @e: A.CypherExpr -> @x: String -> @nid: U32 -> @at: At(pre, A.clause_reading{A.clause_unwind{e, x}}, more, pr, db0, p, procs, scope, db, rows, nid) -> Q.UnwindClause(e, x, db, p, rows, rows_step(db, QE.unwind_rows_go(~QE.subquery_hook_5, e, x, rows, db, p, Nil{}, None{})))

# proved: SpecUnwindProof.unwind_step

def WithStep() -> Type:
  @pre: CS() -> @more: CS() -> @pr: Maybe<&2, A.CypherProjection> -> @db0: R.CypherDatabase -> @p: S.Row() -> @procs: Procs() -> @scope: List<&2, String> -> @db: R.CypherDatabase -> @rows: Rows() -> @x: A.CypherProjection -> @nid: U32 -> @at: At(pre, A.clause_reading{A.clause_with{x}}, more, pr, db0, p, procs, scope, db, rows, nid) -> Q.WithClause(x, scope, db, p, rows, with_of(db, PRJ.evaluate_projection_hook(~QE.subquery_hook_5, x, rows, db, p)))

law with_step:
  WithStep()

def CallStep() -> Type:
  @pre: CS() -> @more: CS() -> @pr: Maybe<&2, A.CypherProjection> -> @db0: R.CypherDatabase -> @p: S.Row() -> @procs: Procs() -> @scope: List<&2, String> -> @db: R.CypherDatabase -> @rows: Rows() -> @call: A.CypherProcedureCall -> @nid: U32 -> @at: At(pre, A.clause_reading{A.clause_call{call}}, more, pr, db0, p, procs, scope, db, rows, nid) -> Q.CallClause(A.clause_call{call}, db, p, procs, rows, rows_step(db, PR.eval_procedure_call(~PR.default_custom_run, call, rows, db, p, procs)))

law call_step:
  CallStep()

# CALL { }: its rows and the graph after, and the fresh id stays fresh
def SubqueryStep() -> Type:
  @pre: CS() -> @more: CS() -> @pr: Maybe<&2, A.CypherProjection> -> @db0: R.CypherDatabase -> @p: S.Row() -> @procs: Procs() -> @scope: List<&2, String> -> @db: R.CypherDatabase -> @rows: Rows() -> @tokens: List<&2, T.CypherToken> -> @nid: U32 -> @at: At(pre, A.clause_reading{A.clause_subquery{tokens}}, more, pr, db0, p, procs, scope, db, rows, nid) -> Q.Clause(A.clause_reading{A.clause_subquery{tokens}}, scope, db, p, procs, rows, out_step(R.eval_bind(A.CypherQuery, QE.CypherClausesOut, QE.parse_subquery_tokens(tokens), query => QE.call_subquery_rows(~QE.subquery_hook_5, query, XP.tokens_have_update(tokens), rows, db, nid, p, Nil{}))))

law subquery_step:
  SubqueryStep()

def UpdateStep() -> Type:
  @pre: CS() -> @more: CS() -> @pr: Maybe<&2, A.CypherProjection> -> @db0: R.CypherDatabase -> @p: S.Row() -> @procs: Procs() -> @scope: List<&2, String> -> @db: R.CypherDatabase -> @rows: Rows() -> @u: A.CypherUpdatingClause -> @nid: U32 -> @at: At(pre, A.clause_updating{u}, more, pr, db0, p, procs, scope, db, rows, nid) -> Q.Clause(A.clause_updating{u}, scope, db, p, procs, rows, out_step(QE.apply_update(~QE.subquery_hook_5, u, QE.cypher_query_state{db, rows}, nid, p)))

law update_step:
  UpdateStep()

# An UNWIND before a pass-through WITH ... SKIP s LIMIT l makes only its first
# s + l rows (QE.unwind_cap): the WITH gives what it gives on all of them
def UnwindCapSame() -> Type:
  @pre: CS() -> @more: CS() -> @pr: Maybe<&2, A.CypherProjection> -> @db0: R.CypherDatabase -> @p: S.Row() -> @procs: Procs() -> @scope: List<&2, String> -> @db: R.CypherDatabase -> @rows: Rows() -> @e: A.CypherExpr -> @x: String -> @y: A.CypherProjection -> @n: Nat -> @nid: U32 -> @at: At(pre, A.clause_reading{A.clause_unwind{e, x}}, A.clause_reading{A.clause_with{y}} <> more, pr, db0, p, procs, scope, db, rows, nid) -> @hc: ({QE.unwind_cap(A.clause_reading{A.clause_with{y}} <> more) == Some{n} : Maybe<&2, Nat>}) -> {R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, QE.eval_reading_clause(~QE.subquery_hook_5, A.clause_unwind{e, x}, Some{n}, QE.cypher_query_state{db, rows}, p, procs), s => QE.eval_reading_clause(~QE.subquery_hook_5, A.clause_with{y}, QE.unwind_cap(more), s, p, procs)) == R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, QE.eval_reading_clause(~QE.subquery_hook_5, A.clause_unwind{e, x}, None{}, QE.cypher_query_state{db, rows}, p, procs), s => QE.eval_reading_clause(~QE.subquery_hook_5, A.clause_with{y}, QE.unwind_cap(more), s, p, procs)) : ST()}

law unwind_cap_same:
  UnwindCapSame()

# --- RETURN and UNION ------------------------------------------------------------------------

def ReturnStep() -> Type:
  @cs: CS() -> @pr: Maybe<&2, A.CypherProjection> -> @db0: R.CypherDatabase -> @p: S.Row() -> @procs: Procs() -> @db: R.CypherDatabase -> @rows: Rows() -> @x: A.CypherProjection -> @hg: ({S.graph_ok(db0) == True{} : Bool}) -> @hv: Q.Valid(A.query_single{cs, pr}, Q.names(p), procs) -> @hcl: Q.Clauses<cs, Nil{}, db0, p, procs, [[]], Q.goes{db, rows}> -> @hx: ({QE.query_projection(pr, cs, procs) == Some{x} : Maybe<&2, A.CypherProjection>}) -> Q.Returned.go(Some{x}, QE.query_scope_names(cs), db, p, rows, Q.answer_of(QE.finish_query_projection(~QE.subquery_hook_5, Some{x}, QE.cypher_query_state{db, rows}, p, QE.query_scope_names(cs))))

law return_step:
  ReturnStep()

# UNION, from what each branch means
def UnionStep() -> Type:
  @bs: List<&2, A.CypherQuery> -> @all: Bool -> @db: R.CypherDatabase -> @p: S.Row() -> @procs: Procs() -> @hg: ({S.graph_ok(db) == True{} : Bool}) -> @hv: Q.Valid(A.query_union{bs, all}, Q.names(p), procs) -> @hb: (@+b: A.CypherQuery -> @+d: R.CypherDatabase -> S.In(A.CypherQuery, b, bs) -> {S.graph_ok(d) == True{} : Bool} -> Q.BranchMeans(b, d, p, procs, Q.answer_of(QE.eval_single_query(b, d, p, procs)))) -> Q.Union(bs, all, db, p, procs, Q.answer_of(QE.eval_query(A.query_union{bs, all}, db, p, procs)))

law union_step:
  UnionStep()

# --- All of them ------------------------------------------------------------------------------

type Steps is Type:
  steps{
    checked_valid: CheckedValid(),
    refused_invalid: RefusedInvalid(),
    valid_branch: BranchValid(),
    match_step: MatchStep(),
    mandatory_step: MandatoryStep(),
    unwind_step: UnwindStep(),
    with_step: WithStep(),
    call_step: CallStep(),
    subquery_step: SubqueryStep(),
    update_step: UpdateStep(),
    unwind_cap_same: UnwindCapSame(),
    return_step: ReturnStep(),
    union_step: UnionStep(),
  }
