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

def with_step(+db: R.CypherDatabase, r: R.CypherEval<PRJ.CypherProjectionResult>) -> Q.Step:
  match r:
    case R.eval_error{e}:
      Q.stops{R.error_category(e)}
    case R.eval_ok{PRJ.cypher_projection_result{_, rows}}:
      Q.goes{db, envs(rows)}

# --- Where a clause runs ------------------------------------------------------------------

# the clauses pre, from the graph db0 and one empty row, reached db and rows
# with the names scope in scope: each clause related to the next by Clause
type Reach<-pre: CS(), -db0: R.CypherDatabase, -p: S.Row(), -procs: Procs(), -scope: List<&2, String>, -db: R.CypherDatabase, -rows: Rows()> is Type:
  start{hp: {pre == [] : CS()}, hs: {scope == [] : List<&2, String>}, hd: {db == db0 : R.CypherDatabase}, hr: {rows == [[]] : Rows()}}
  after{pre0: CS(), c: A.CypherQueryClause, hp: {pre == List.append(&2, A.CypherQueryClause, pre0, [c]) : CS()}, scope0: List<&2, String>, db1: R.CypherDatabase, rows1: Rows(), k: Reach<pre0, db0, p, procs, scope0, db1, rows1>, hs: {scope == Q.scope_after(c, scope0) : List<&2, String>}, h: Q.Clause(c, scope0, db1, p, procs, rows1, Q.goes{db, rows})}

# the clause c of a valid query (pre, c, more, then pr) runs at scope, db and
# rows, which pre reached from a graph
def At(+pre: CS(), +c: A.CypherQueryClause, +more: CS(), pr: Maybe<&2, A.CypherProjection>, +db0: R.CypherDatabase, +p: S.Row(), +procs: Procs(), +scope: List<&2, String>, +db: R.CypherDatabase, +rows: Rows()) -> Type:
  {S.graph_ok(db0) == True{} : Bool} & Q.Valid(A.query_single{List.append(&2, A.CypherQueryClause, pre, c <> more), pr}, Q.names(p), procs) & Reach<pre, db0, p, procs, scope, db, rows>

# the next fresh id is past the graph's ids (CREATE and MERGE make new ones)
def Inv(+db: R.CypherDatabase, nid: U32) -> Type:
  {U32.is_lt(nid, R.database_fresh_id(db)) == False{} : Bool}

def InvOut(r: OUT()) -> Type:
  match r:
    case R.eval_error{_}:
      Unit
    case R.eval_ok{QE.clauses_out{QE.cypher_query_state{db, _}, nid}}:
      Inv(db, nid)

# --- The checker (the validity round's) -----------------------------------------------------

law checked_valid:
  for q: A.CypherQuery
  for p: S.Row()
  for procs: Procs()
  for b: Bool
  for h: {SEM.check_query(q, p, procs) == R.eval_ok{b} : R.CypherEval<Bool>}
  Q.Valid(q, Q.names(p), procs)

law refused_invalid:
  for q: A.CypherQuery
  for p: S.Row()
  for procs: Procs()
  for e: R.CypherRuntimeError
  for h: {SEM.check_query(q, p, procs) == R.eval_error{e} : R.CypherEval<Bool>}
  Q.Valid(q, Q.names(p), procs) -> Empty

# a branch of a valid UNION is a valid query
law valid_branch:
  for bs: List<&2, A.CypherQuery>
  for all: Bool
  for b: A.CypherQuery
  for p: S.Row()
  for procs: Procs()
  for hv: Q.Valid(A.query_union{bs, all}, Q.names(p), procs)
  for hb: S.In(A.CypherQuery, b, bs)
  Q.Valid(b, Q.names(p), procs)

# --- One law for each kind of clause ----------------------------------------------------------

# MATCH and OPTIONAL MATCH (SpecLaws.match_right is the step for each row)
law match_step:
  for pre: CS()
  for more: CS()
  for pr: Maybe<&2, A.CypherProjection>
  for db0: R.CypherDatabase
  for p: S.Row()
  for procs: Procs()
  for scope: List<&2, String>
  for db: R.CypherDatabase
  for rows: Rows()
  for optional: Bool
  for pattern: A.CypherPattern
  for w: Maybe<&2, A.CypherExpr>
  for at: At(pre, A.clause_reading{A.clause_match{optional, pattern, w}}, more, pr, db0, p, procs, scope, db, rows)
  Q.MatchClause(pattern, w, optional, False{}, db, p, rows, rows_step(db, QE.match_rows_where_go(~QE.subquery_hook_5, pattern, w, rows, optional, False{}, db, p, Nil{})))

law mandatory_step:
  for pre: CS()
  for more: CS()
  for pr: Maybe<&2, A.CypherProjection>
  for db0: R.CypherDatabase
  for p: S.Row()
  for procs: Procs()
  for scope: List<&2, String>
  for db: R.CypherDatabase
  for rows: Rows()
  for pattern: A.CypherPattern
  for w: Maybe<&2, A.CypherExpr>
  for at: At(pre, A.clause_reading{A.clause_mandatory_match{pattern, w}}, more, pr, db0, p, procs, scope, db, rows)
  Q.MatchClause(pattern, w, False{}, True{}, db, p, rows, rows_step(db, QE.match_rows_where_go(~QE.subquery_hook_5, pattern, w, rows, False{}, True{}, db, p, Nil{})))

law unwind_step:
  for pre: CS()
  for more: CS()
  for pr: Maybe<&2, A.CypherProjection>
  for db0: R.CypherDatabase
  for p: S.Row()
  for procs: Procs()
  for scope: List<&2, String>
  for db: R.CypherDatabase
  for rows: Rows()
  for e: A.CypherExpr
  for x: String
  for at: At(pre, A.clause_reading{A.clause_unwind{e, x}}, more, pr, db0, p, procs, scope, db, rows)
  Q.UnwindClause(e, x, db, p, rows, rows_step(db, QE.unwind_rows_go(~QE.subquery_hook_5, e, x, rows, db, p, Nil{}, None{})))

law with_step:
  for pre: CS()
  for more: CS()
  for pr: Maybe<&2, A.CypherProjection>
  for db0: R.CypherDatabase
  for p: S.Row()
  for procs: Procs()
  for scope: List<&2, String>
  for db: R.CypherDatabase
  for rows: Rows()
  for x: A.CypherProjection
  for at: At(pre, A.clause_reading{A.clause_with{x}}, more, pr, db0, p, procs, scope, db, rows)
  Q.WithClause(x, scope, db, p, rows, with_step(db, PRJ.evaluate_projection_hook(~QE.subquery_hook_5, x, rows, db, p)))

law call_step:
  for pre: CS()
  for more: CS()
  for pr: Maybe<&2, A.CypherProjection>
  for db0: R.CypherDatabase
  for p: S.Row()
  for procs: Procs()
  for scope: List<&2, String>
  for db: R.CypherDatabase
  for rows: Rows()
  for call: A.CypherProcedureCall
  for at: At(pre, A.clause_reading{A.clause_call{call}}, more, pr, db0, p, procs, scope, db, rows)
  Q.CallClause(A.clause_call{call}, db, p, procs, rows, rows_step(db, PR.eval_procedure_call(~PR.default_custom_run, call, rows, db, p, procs)))

# CALL { }: its rows and the graph after, and the fresh id stays fresh
law subquery_step:
  for pre: CS()
  for more: CS()
  for pr: Maybe<&2, A.CypherProjection>
  for db0: R.CypherDatabase
  for p: S.Row()
  for procs: Procs()
  for scope: List<&2, String>
  for db: R.CypherDatabase
  for rows: Rows()
  for tokens: List<&2, T.CypherToken>
  for nid: U32
  for at: At(pre, A.clause_reading{A.clause_subquery{tokens}}, more, pr, db0, p, procs, scope, db, rows)
  for hn: Inv(db, nid)
  Q.Clause(A.clause_reading{A.clause_subquery{tokens}}, scope, db, p, procs, rows, out_step(R.eval_bind(A.CypherQuery, QE.CypherClausesOut, QE.parse_subquery_tokens(tokens), query => QE.call_subquery_rows(~QE.subquery_hook_5, query, XP.tokens_have_update(tokens), rows, db, nid, p, Nil{}))))
    & InvOut(R.eval_bind(A.CypherQuery, QE.CypherClausesOut, QE.parse_subquery_tokens(tokens), query => QE.call_subquery_rows(~QE.subquery_hook_5, query, XP.tokens_have_update(tokens), rows, db, nid, p, Nil{})))

law update_step:
  for pre: CS()
  for more: CS()
  for pr: Maybe<&2, A.CypherProjection>
  for db0: R.CypherDatabase
  for p: S.Row()
  for procs: Procs()
  for scope: List<&2, String>
  for db: R.CypherDatabase
  for rows: Rows()
  for u: A.CypherUpdatingClause
  for nid: U32
  for at: At(pre, A.clause_updating{u}, more, pr, db0, p, procs, scope, db, rows)
  for hn: Inv(db, nid)
  Q.Clause(A.clause_updating{u}, scope, db, p, procs, rows, out_step(QE.apply_update(~QE.subquery_hook_5, u, QE.cypher_query_state{db, rows}, nid, p)))
    & InvOut(QE.apply_update(~QE.subquery_hook_5, u, QE.cypher_query_state{db, rows}, nid, p))

# An UNWIND before a pass-through WITH ... SKIP s LIMIT l makes only its first
# s + l rows (QE.unwind_cap): the WITH gives what it gives on all of them
law unwind_cap_same:
  for pre: CS()
  for more: CS()
  for pr: Maybe<&2, A.CypherProjection>
  for db0: R.CypherDatabase
  for p: S.Row()
  for procs: Procs()
  for scope: List<&2, String>
  for db: R.CypherDatabase
  for rows: Rows()
  for e: A.CypherExpr
  for x: String
  for y: A.CypherProjection
  for n: Nat
  for at: At(pre, A.clause_reading{A.clause_unwind{e, x}}, A.clause_reading{A.clause_with{y}} <> more, pr, db0, p, procs, scope, db, rows)
  for hc: {QE.unwind_cap(A.clause_reading{A.clause_with{y}} <> more) == Some{n} : Maybe<&2, Nat>}
  {R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, QE.eval_reading_clause(~QE.subquery_hook_5, A.clause_unwind{e, x}, Some{n}, QE.cypher_query_state{db, rows}, p, procs), s => QE.eval_reading_clause(~QE.subquery_hook_5, A.clause_with{y}, QE.unwind_cap(more), s, p, procs))
    == R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, QE.eval_reading_clause(~QE.subquery_hook_5, A.clause_unwind{e, x}, None{}, QE.cypher_query_state{db, rows}, p, procs), s => QE.eval_reading_clause(~QE.subquery_hook_5, A.clause_with{y}, QE.unwind_cap(more), s, p, procs)) : ST()}

# --- RETURN and UNION ------------------------------------------------------------------------

law return_step:
  for cs: CS()
  for pr: Maybe<&2, A.CypherProjection>
  for db0: R.CypherDatabase
  for p: S.Row()
  for procs: Procs()
  for db: R.CypherDatabase
  for rows: Rows()
  for x: A.CypherProjection
  for hg: {S.graph_ok(db0) == True{} : Bool}
  for hv: Q.Valid(A.query_single{cs, pr}, Q.names(p), procs)
  for hcl: Q.Clauses<cs, Nil{}, db0, p, procs, [[]], Q.goes{db, rows}>
  for hx: {QE.query_projection(pr, cs, procs) == Some{x} : Maybe<&2, A.CypherProjection>}
  Q.Returned.go(Some{x}, QE.query_scope_names(cs), db, p, rows, Q.answer_of(QE.finish_query_projection(~QE.subquery_hook_5, Some{x}, QE.cypher_query_state{db, rows}, p, QE.query_scope_names(cs))))

# UNION, from what each branch means
law union_step:
  for bs: List<&2, A.CypherQuery>
  for all: Bool
  for db: R.CypherDatabase
  for p: S.Row()
  for procs: Procs()
  for hg: {S.graph_ok(db) == True{} : Bool}
  for hv: Q.Valid(A.query_union{bs, all}, Q.names(p), procs)
  for hb: @+b: A.CypherQuery -> @+d: R.CypherDatabase -> S.In(A.CypherQuery, b, bs) -> {S.graph_ok(d) == True{} : Bool} -> Q.BranchMeans(b, d, p, procs, Q.answer_of(QE.eval_single_query(b, d, p, procs)))
  Q.Union(bs, all, db, p, procs, Q.answer_of(QE.eval_query(A.query_union{bs, all}, db, p, procs)))
