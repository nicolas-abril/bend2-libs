# The proof of SpecLaws.run_right: every query is answered right. A query the
# checker accepts is valid and gets an answer it means; one it refuses is not
# valid, and is refused. The proof follows the evaluator (QE.eval_query): a
# single query runs its clauses (eval_query_clauses_go), one step for each
# clause, then its RETURN (finish_query_projection); a UNION runs its branches
# (eval_union_branches_go). What each step does is a law of SpecRunSteps,
# open until proved there: the checker's two laws, one law for each kind of
# clause, the row cap of UNWIND, RETURN and UNION. This file proves the rest:
# the induction over the clauses, the single query, the union, the top law.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Spec.bend as S
import ./SpecQuery.bend as Q
import ./SpecLaws.bend as SL
import ./SpecRunSteps.bend as RS
import ./QueryEval.bend as QE
import ./ProjectionEval.bend as PRJ
import ./ProcedureEval.bend as PR
import ./Semantic.bend as SEM
import ./Tokens.bend as T
import ./ExtendedParser.bend as XP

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

def GO(+cs: CS(), +db: R.CypherDatabase, +rows: Rows(), +nid: U32, +p: S.Row(), +procs: Procs()) -> OUT():
  QE.eval_query_clauses_go(~QE.subquery_hook_5, cs, QE.cypher_query_state{db, rows}, nid, p, procs)

# --- Small facts ------------------------------------------------------------------------------

def bind_assoc(-X: Data, -Y: Data, -Z: Data, m: R.CypherEval<X>, f: X -> R.CypherEval<Y>, g: Y -> R.CypherEval<Z>) -> {R.eval_bind(Y, Z, R.eval_bind(X, Y, m, f), g) == R.eval_bind(X, Z, m, x => R.eval_bind(Y, Z, f(x), g)) : R.CypherEval<Z>}:
  match m:
    case R.eval_error{_}:
      {==}
    case R.eval_ok{_}:
      {==}

def app_assoc(+xs: CS(), +c: A.CypherQueryClause, +ys: CS()) -> {List.append(&2, A.CypherQueryClause, List.append(&2, A.CypherQueryClause, xs, [c]), ys) == List.append(&2, A.CypherQueryClause, xs, c <> ys) : CS()}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      Equal.cong(CS(), CS(), l => x <> l, List.append(&2, A.CypherQueryClause, List.append(&2, A.CypherQueryClause, rest, [c]), ys), List.append(&2, A.CypherQueryClause, rest, c <> ys), app_assoc(rest, c, ys))

def lt_irrefl(n: Nat) -> {Nat.is_lt(n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      lt_irrefl(m)

# the query with c moved from the clauses after to the clauses before
def valid_next(+pre: CS(), +c: A.CypherQueryClause, +more: CS(), +pr: Maybe<&2, A.CypherProjection>, +p: S.Row(), +procs: Procs(), hv: Q.Valid(A.query_single{List.append(&2, A.CypherQueryClause, pre, c <> more), pr}, Q.names(p), procs)) -> Q.Valid(A.query_single{List.append(&2, A.CypherQueryClause, List.append(&2, A.CypherQueryClause, pre, [c]), more), pr}, Q.names(p), procs):
  %Equal.sym(CS(), List.append(&2, A.CypherQueryClause, List.append(&2, A.CypherQueryClause, pre, [c]), more), List.append(&2, A.CypherQueryClause, pre, c <> more), app_assoc(pre, c, more)) : Q.Valid(A.query_single{_, pr}, Q.names(p), procs)
  hv

# --- A reading clause's step: its rows, on the graph it was given ------------------------------

def from_rows(x: R.CypherEval<Rows()>, +db: R.CypherDatabase, P: Q.Step -> Type, h: P(RS.rows_step(db, x))) -> P(RS.state_step(R.eval_bind(Rows(), QE.CypherQueryState, x, m => R.eval_ok{QE.cypher_query_state{db, m}}))):
  match x:
    case R.eval_error{_}:
      h
    case R.eval_ok{_}:
      h

def with_state(+db: R.CypherDatabase, x: R.CypherEval<PRJ.CypherProjectionResult>) -> ST():
  R.eval_bind(PRJ.CypherProjectionResult, QE.CypherQueryState, x, result => R.eval_ok{QE.cypher_query_state{db, R.runtime_list_map(PRJ.CypherProjectedRow, List<&2, R.CypherBinding>, QE.projected_row_env, QE.projection_result_rows(result))}})

def from_with(x: R.CypherEval<PRJ.CypherProjectionResult>, +db: R.CypherDatabase, P: Q.Step -> Type, h: P(RS.with_of(db, x))) -> P(RS.state_step(with_state(db, x))):
  match x:
    case R.eval_error{_}:
      h
    case R.eval_ok{PRJ.cypher_projection_result{_, _}}:
      h

# --- The row cap of UNWIND changes nothing ------------------------------------------------------

def RD(+rc: A.CypherReadingClause, cap: Maybe<&2, Nat>, +db: R.CypherDatabase, +rows: Rows(), +p: S.Row(), +procs: Procs()) -> ST():
  QE.eval_reading_clause(~QE.subquery_hook_5, rc, cap, QE.cypher_query_state{db, rows}, p, procs)

def K(+more: CS(), +nid: U32, +p: S.Row(), +procs: Procs()) -> QE.CypherQueryState -> OUT():
  s => QE.eval_query_clauses_go(~QE.subquery_hook_5, more, s, nid, p, procs)

def WK(+y: A.CypherProjection, +more: CS(), +p: S.Row(), +procs: Procs()) -> QE.CypherQueryState -> ST():
  s => QE.eval_reading_clause(~QE.subquery_hook_5, A.clause_with{y}, QE.unwind_cap(more), s, p, procs)

def capped(
  ~same_law: RS.UnwindCapSame(), +pre: CS(), +e: A.CypherExpr, +x: String, +y: A.CypherProjection, +more: CS(), +pr: Maybe<&2, A.CypherProjection>, +db0: R.CypherDatabase, +p: S.Row(), +procs: Procs(), +scope: List<&2, String>, +db: R.CypherDatabase, +rows: Rows(), +nid: U32,
  at: RS.At(pre, A.clause_reading{A.clause_unwind{e, x}}, A.clause_reading{A.clause_with{y}} <> more, pr, db0, p, procs, scope, db, rows, nid),
  mc: Maybe<&2, Nat>,
  hm: {QE.unwind_cap(A.clause_reading{A.clause_with{y}} <> more) == mc : Maybe<&2, Nat>}
) -> {R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), K(A.clause_reading{A.clause_with{y}} <> more, nid, p, procs)) == R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, RD(A.clause_unwind{e, x}, mc, db, rows, p, procs), K(A.clause_reading{A.clause_with{y}} <> more, nid, p, procs)) : OUT()}:
  match mc:
    case None{}:
      {==}
    case Some{+n}:
      Equal.trans(OUT(), R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), s => R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, WK(y, more, p, procs)(s), K(more, nid, p, procs))), R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), WK(y, more, p, procs)), K(more, nid, p, procs)), R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, RD(A.clause_unwind{e, x}, Some{n}, db, rows, p, procs), s => R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, WK(y, more, p, procs)(s), K(more, nid, p, procs))),
        Equal.sym(OUT(), R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), WK(y, more, p, procs)), K(more, nid, p, procs)), R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), s => R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, WK(y, more, p, procs)(s), K(more, nid, p, procs))), bind_assoc(QE.CypherQueryState, QE.CypherQueryState, QE.CypherClausesOut, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), WK(y, more, p, procs), K(more, nid, p, procs))),
        Equal.trans(OUT(), R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), WK(y, more, p, procs)), K(more, nid, p, procs)), R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, RD(A.clause_unwind{e, x}, Some{n}, db, rows, p, procs), WK(y, more, p, procs)), K(more, nid, p, procs)), R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, RD(A.clause_unwind{e, x}, Some{n}, db, rows, p, procs), s => R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, WK(y, more, p, procs)(s), K(more, nid, p, procs))),
          Equal.cong(ST(), OUT(), m => R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, m, K(more, nid, p, procs)), R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), WK(y, more, p, procs)), R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, RD(A.clause_unwind{e, x}, Some{n}, db, rows, p, procs), WK(y, more, p, procs)), Equal.sym(ST(), R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, RD(A.clause_unwind{e, x}, Some{n}, db, rows, p, procs), WK(y, more, p, procs)), R.eval_bind(QE.CypherQueryState, QE.CypherQueryState, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), WK(y, more, p, procs)), same_law(pre, more, pr, db0, p, procs, scope, db, rows, e, x, y, n, nid, at, hm))),
          bind_assoc(QE.CypherQueryState, QE.CypherQueryState, QE.CypherClausesOut, RD(A.clause_unwind{e, x}, Some{n}, db, rows, p, procs), WK(y, more, p, procs), K(more, nid, p, procs))))

# the evaluator's step for an UNWIND, its cap aside
def unwind_uncap(
  ~same_law: RS.UnwindCapSame(), +pre: CS(), +e: A.CypherExpr, +x: String, more: CS(), +pr: Maybe<&2, A.CypherProjection>, +db0: R.CypherDatabase, +p: S.Row(), +procs: Procs(), +scope: List<&2, String>, +db: R.CypherDatabase, +rows: Rows(), +nid: U32,
  at: RS.At(pre, A.clause_reading{A.clause_unwind{e, x}}, more, pr, db0, p, procs, scope, db, rows, nid)
) -> {R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), K(more, nid, p, procs)) == R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, RD(A.clause_unwind{e, x}, QE.unwind_cap(more), db, rows, p, procs), K(more, nid, p, procs)) : OUT()}:
  match more:
    case Nil{}:
      {==}
    case A.clause_updating{+u} <> +rest:
      {==}
    case A.clause_reading{A.clause_with{+y}} <> +rest:
      capped(~same_law, pre, e, x, y, rest, pr, db0, p, procs, scope, db, rows, nid, at, QE.unwind_cap(A.clause_reading{A.clause_with{y}} <> rest), {==})
    case A.clause_reading{A.clause_match{+o, +pat, +w}} <> +rest:
      {==}
    case A.clause_reading{A.clause_mandatory_match{+pat, +w}} <> +rest:
      {==}
    case A.clause_reading{A.clause_unwind{+e2, +x2}} <> +rest:
      {==}
    case A.clause_reading{A.clause_call{+call}} <> +rest:
      {==}
    case A.clause_reading{A.clause_subquery{+tokens}} <> +rest:
      {==}

# CALL { }: the subquery run on the rows
def SF(+tokens: List<&2, T.CypherToken>, +rows: Rows(), +db: R.CypherDatabase, +nid: U32, +p: S.Row()) -> A.CypherQuery -> OUT():
  query => QE.call_subquery_rows(~QE.subquery_hook_5, query, XP.tokens_have_update(tokens), rows, db, nid, p, Nil{})

# --- The clauses, one after the other -----------------------------------------------------------
# The query is whole, valid; pre is the clauses run, at scope, db, rows, nid.

def valid_at(~whole: CS(), ~pr: Maybe<&2, A.CypherProjection>, ~db0: R.CypherDatabase, ~p: S.Row(), ~procs: Procs(), ~hg: {S.graph_ok(db0) == True{} : Bool}, ~hv: Q.Valid(A.query_single{whole, pr}, Q.names(p), procs), +xs: CS(), hw: {xs == whole : CS()}) -> Q.Valid(A.query_single{xs, pr}, Q.names(p), procs):
  %Equal.sym(CS(), xs, whole, hw) : Q.Valid(A.query_single{_, pr}, Q.names(p), procs)
  hv

def at_of(~whole: CS(), ~pr: Maybe<&2, A.CypherProjection>, ~db0: R.CypherDatabase, ~p: S.Row(), ~procs: Procs(), ~hg: {S.graph_ok(db0) == True{} : Bool}, ~hv: Q.Valid(A.query_single{whole, pr}, Q.names(p), procs), +pre: CS(), +c: A.CypherQueryClause, +more: CS(), +scope: List<&2, String>, +db: R.CypherDatabase, +rows: Rows(), +nid: U32, +hw: {List.append(&2, A.CypherQueryClause, pre, c <> more) == whole : CS()}, +ran: RS.Ran<pre, db0, p, procs, scope, db, rows, nid>) -> RS.At(pre, c, more, pr, db0, p, procs, scope, db, rows, nid):
  (hg, (valid_at(~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, List.append(&2, A.CypherQueryClause, pre, c <> more), hw), ran))

type IH<-c: A.CypherQueryClause, -more: CS(), -scope: List<&2, String>, -db: R.CypherDatabase, -rows: Rows(), -nid: U32, -p: S.Row(), -procs: Procs()> is Type:
  ih{go: @+db1: R.CypherDatabase -> @+rows1: Rows() -> @+nid1: U32 -> {RS.GO1(c, db, rows, nid, p, procs) == R.eval_ok{QE.clauses_out{QE.cypher_query_state{db1, rows1}, nid1}} : OUT()} -> Q.Clauses<more, Q.scope_after(c, scope), db1, p, procs, rows1, RS.out_step(GO(more, db1, rows1, nid1, p, procs))>}

# a step that hands on clauses_out (an update, CALL { })
def cons_out(+c: A.CypherQueryClause, +more: CS(), +scope: List<&2, String>, +db: R.CypherDatabase, +rows: Rows(), +nid: U32, +p: S.Row(), +procs: Procs(), r: OUT(), h: Q.Clause(c, scope, db, p, procs, rows, RS.out_step(r)), hr: {RS.GO1(c, db, rows, nid, p, procs) == R.eval_bind(QE.CypherClausesOut, QE.CypherClausesOut, r, +out => R.eval_ok{QE.clauses_out{QE.clauses_out_state(out), QE.clauses_out_next_id(out)}}) : OUT()}, k: IH<c, more, scope, db, rows, nid, p, procs>) -> Q.Clauses<c <> more, scope, db, p, procs, rows, RS.out_step(R.eval_bind(QE.CypherClausesOut, QE.CypherClausesOut, r, +out => QE.eval_query_clauses_go(~QE.subquery_hook_5, more, QE.clauses_out_state(out), QE.clauses_out_next_id(out), p, procs)))>:
  match r:
    case R.eval_error{e}:
      Q.StopsAt{c, more, {==}, R.error_category(e), h, {==}}
    case R.eval_ok{QE.clauses_out{QE.cypher_query_state{+db1, +rows1}, +nid1}}:
      match k:
        case ih{go}:
          Q.GoesOn{c, more, {==}, db1, rows1, h, go(db1, rows1, nid1, hr)}

# a step that hands on a state (a reading clause)
def cons_state(+c: A.CypherQueryClause, +more: CS(), +scope: List<&2, String>, +db: R.CypherDatabase, +rows: Rows(), +nid: U32, +p: S.Row(), +procs: Procs(), r: ST(), h: Q.Clause(c, scope, db, p, procs, rows, RS.state_step(r)), hr: {RS.GO1(c, db, rows, nid, p, procs) == R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, r, s => R.eval_ok{QE.clauses_out{s, nid}}) : OUT()}, k: IH<c, more, scope, db, rows, nid, p, procs>) -> Q.Clauses<c <> more, scope, db, p, procs, rows, RS.out_step(R.eval_bind(QE.CypherQueryState, QE.CypherClausesOut, r, K(more, nid, p, procs)))>:
  match r:
    case R.eval_error{e}:
      Q.StopsAt{c, more, {==}, R.error_category(e), h, {==}}
    case R.eval_ok{QE.cypher_query_state{+db1, +rows1}}:
      match k:
        case ih{go}:
          Q.GoesOn{c, more, {==}, db1, rows1, h, go(db1, rows1, nid, hr)}

def clauses_step(
  ~upd: RS.UpdateStep(), ~sub: RS.SubqueryStep(), ~mat: RS.MatchStep(), ~man: RS.MandatoryStep(), ~unw: RS.UnwindStep(), ~wit: RS.WithStep(), ~cal: RS.CallStep(), ~same_law: RS.UnwindCapSame(),
  ~whole: CS(), ~pr: Maybe<&2, A.CypherProjection>, ~db0: R.CypherDatabase, ~p: S.Row(), ~procs: Procs(), ~hg: {S.graph_ok(db0) == True{} : Bool}, ~hv: Q.Valid(A.query_single{whole, pr}, Q.names(p), procs),
  c: A.CypherQueryClause, +more: CS(), +pre: CS(), +scope: List<&2, String>, +db: R.CypherDatabase, +rows: Rows(), +nid: U32,
  +hw: {List.append(&2, A.CypherQueryClause, pre, c <> more) == whole : CS()},
  +ran: RS.Ran<pre, db0, p, procs, scope, db, rows, nid>,
  k: IH<c, more, scope, db, rows, nid, p, procs>
) -> Q.Clauses<c <> more, scope, db, p, procs, rows, RS.out_step(GO(c <> more, db, rows, nid, p, procs))>:
  match c:
    case A.clause_updating{+u}:
      cons_out(A.clause_updating{u}, more, scope, db, rows, nid, p, procs, QE.apply_update(~QE.subquery_hook_5, u, QE.cypher_query_state{db, rows}, nid, p), upd(pre, more, pr, db0, p, procs, scope, db, rows, u, nid, at_of(~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, pre, A.clause_updating{u}, more, scope, db, rows, nid, hw, ran)), {==}, k)
    case A.clause_reading{A.clause_subquery{+tokens}}:
      %bind_assoc(A.CypherQuery, QE.CypherClausesOut, QE.CypherClausesOut, QE.parse_subquery_tokens(tokens), SF(tokens, rows, db, nid, p), +out => QE.eval_query_clauses_go(~QE.subquery_hook_5, more, QE.clauses_out_state(out), QE.clauses_out_next_id(out), p, procs)) : Q.Clauses<A.clause_reading{A.clause_subquery{tokens}} <> more, scope, db, p, procs, rows, RS.out_step(_)>
      cons_out(A.clause_reading{A.clause_subquery{tokens}}, more, scope, db, rows, nid, p, procs, R.eval_bind(A.CypherQuery, QE.CypherClausesOut, QE.parse_subquery_tokens(tokens), SF(tokens, rows, db, nid, p)), sub(pre, more, pr, db0, p, procs, scope, db, rows, tokens, nid, at_of(~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, pre, A.clause_reading{A.clause_subquery{tokens}}, more, scope, db, rows, nid, hw, ran)), Equal.sym(OUT(), R.eval_bind(QE.CypherClausesOut, QE.CypherClausesOut, R.eval_bind(A.CypherQuery, QE.CypherClausesOut, QE.parse_subquery_tokens(tokens), SF(tokens, rows, db, nid, p)), +out => R.eval_ok{QE.clauses_out{QE.clauses_out_state(out), QE.clauses_out_next_id(out)}}), R.eval_bind(A.CypherQuery, QE.CypherClausesOut, QE.parse_subquery_tokens(tokens), x => R.eval_bind(QE.CypherClausesOut, QE.CypherClausesOut, SF(tokens, rows, db, nid, p)(x), +out => R.eval_ok{QE.clauses_out{QE.clauses_out_state(out), QE.clauses_out_next_id(out)}})), bind_assoc(A.CypherQuery, QE.CypherClausesOut, QE.CypherClausesOut, QE.parse_subquery_tokens(tokens), SF(tokens, rows, db, nid, p), +out => R.eval_ok{QE.clauses_out{QE.clauses_out_state(out), QE.clauses_out_next_id(out)}})), k)
    case A.clause_reading{A.clause_match{+o, +pat, +w}}:
      cons_state(A.clause_reading{A.clause_match{o, pat, w}}, more, scope, db, rows, nid, p, procs, RD(A.clause_match{o, pat, w}, None{}, db, rows, p, procs), from_rows(QE.match_rows_where_go(~QE.subquery_hook_5, pat, w, rows, o, False{}, db, p, Nil{}), db, s => Q.MatchClause(pat, w, o, False{}, db, p, rows, s), mat(pre, more, pr, db0, p, procs, scope, db, rows, o, pat, w, nid, at_of(~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, pre, A.clause_reading{A.clause_match{o, pat, w}}, more, scope, db, rows, nid, hw, ran))), {==}, k)
    case A.clause_reading{A.clause_mandatory_match{+pat, +w}}:
      cons_state(A.clause_reading{A.clause_mandatory_match{pat, w}}, more, scope, db, rows, nid, p, procs, RD(A.clause_mandatory_match{pat, w}, None{}, db, rows, p, procs), from_rows(QE.match_rows_where_go(~QE.subquery_hook_5, pat, w, rows, False{}, True{}, db, p, Nil{}), db, s => Q.MatchClause(pat, w, False{}, True{}, db, p, rows, s), man(pre, more, pr, db0, p, procs, scope, db, rows, pat, w, nid, at_of(~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, pre, A.clause_reading{A.clause_mandatory_match{pat, w}}, more, scope, db, rows, nid, hw, ran))), {==}, k)
    case A.clause_reading{A.clause_unwind{+e, +x}}:
      %unwind_uncap(~same_law, pre, e, x, more, pr, db0, p, procs, scope, db, rows, nid, at_of(~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, pre, A.clause_reading{A.clause_unwind{e, x}}, more, scope, db, rows, nid, hw, ran)) : Q.Clauses<A.clause_reading{A.clause_unwind{e, x}} <> more, scope, db, p, procs, rows, RS.out_step(_)>
      cons_state(A.clause_reading{A.clause_unwind{e, x}}, more, scope, db, rows, nid, p, procs, RD(A.clause_unwind{e, x}, None{}, db, rows, p, procs), from_rows(QE.unwind_rows_go(~QE.subquery_hook_5, e, x, rows, db, p, Nil{}, None{}), db, s => Q.UnwindClause(e, x, db, p, rows, s), unw(pre, more, pr, db0, p, procs, scope, db, rows, e, x, nid, at_of(~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, pre, A.clause_reading{A.clause_unwind{e, x}}, more, scope, db, rows, nid, hw, ran))), {==}, k)
    case A.clause_reading{A.clause_with{+y}}:
      cons_state(A.clause_reading{A.clause_with{y}}, more, scope, db, rows, nid, p, procs, RD(A.clause_with{y}, None{}, db, rows, p, procs), from_with(PRJ.evaluate_projection_hook(~QE.subquery_hook_5, y, rows, db, p), db, s => Q.WithClause(y, scope, db, p, rows, s), wit(pre, more, pr, db0, p, procs, scope, db, rows, y, nid, at_of(~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, pre, A.clause_reading{A.clause_with{y}}, more, scope, db, rows, nid, hw, ran))), {==}, k)
    case A.clause_reading{A.clause_call{+call}}:
      cons_state(A.clause_reading{A.clause_call{call}}, more, scope, db, rows, nid, p, procs, RD(A.clause_call{call}, None{}, db, rows, p, procs), from_rows(PR.eval_procedure_call(~PR.default_custom_run, call, rows, db, p, procs), db, s => Q.CallClause(A.clause_call{call}, db, p, procs, rows, s), cal(pre, more, pr, db0, p, procs, scope, db, rows, call, nid, at_of(~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, pre, A.clause_reading{A.clause_call{call}}, more, scope, db, rows, nid, hw, ran))), {==}, k)

def clauses_right(
  ~upd: RS.UpdateStep(), ~sub: RS.SubqueryStep(), ~mat: RS.MatchStep(), ~man: RS.MandatoryStep(), ~unw: RS.UnwindStep(), ~wit: RS.WithStep(), ~cal: RS.CallStep(), ~same_law: RS.UnwindCapSame(),
  ~whole: CS(), ~pr: Maybe<&2, A.CypherProjection>, ~db0: R.CypherDatabase, ~p: S.Row(), ~procs: Procs(), ~hg: {S.graph_ok(db0) == True{} : Bool}, ~hv: Q.Valid(A.query_single{whole, pr}, Q.names(p), procs),
  cs: CS(), +pre: CS(), +scope: List<&2, String>, +db: R.CypherDatabase, +rows: Rows(), +nid: U32,
  +hw: {List.append(&2, A.CypherQueryClause, pre, cs) == whole : CS()},
  +ran: RS.Ran<pre, db0, p, procs, scope, db, rows, nid>
) -> Q.Clauses<cs, scope, db, p, procs, rows, RS.out_step(GO(cs, db, rows, nid, p, procs))>:
  match cs:
    case Nil{}:
      Q.NoMore{{==}, {==}}
    case +c <> +more:
      clauses_step(~upd, ~sub, ~mat, ~man, ~unw, ~wit, ~cal, ~same_law, ~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, c, more, pre, scope, db, rows, nid, hw, ran, ih{+db1 => +rows1 => +nid1 => heq => clauses_right(~upd, ~sub, ~mat, ~man, ~unw, ~wit, ~cal, ~same_law, ~whole, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, more, List.append(&2, A.CypherQueryClause, pre, [c]), Q.scope_after(c, scope), db1, rows1, nid1, Equal.trans(CS(), List.append(&2, A.CypherQueryClause, List.append(&2, A.CypherQueryClause, pre, [c]), more), List.append(&2, A.CypherQueryClause, pre, c <> more), whole, app_assoc(pre, c, more), hw), RS.ran_after{pre, c, {==}, scope, db, rows, nid, ran, {==}, heq})})

# --- A single query: its clauses, then its RETURN ---------------------------------------------

def SCOPE(+cs: CS()) -> List<&2, String>:
  QE.query_scope_names(cs)

def FIN(+m: Maybe<&2, A.CypherProjection>, +cs: CS(), +p: S.Row()) -> QE.CypherClausesOut -> R.CypherEval<QE.CypherQueryResult>:
  out => QE.finish_query_projection(~QE.subquery_hook_5, m, QE.clauses_out_state(out), p, QE.query_scope_names(cs))

def ret_go(~ret: RS.ReturnStep(), ~cs: CS(), ~pr: Maybe<&2, A.CypherProjection>, ~db0: R.CypherDatabase, ~p: S.Row(), ~procs: Procs(), ~hg: {S.graph_ok(db0) == True{} : Bool}, ~hv: Q.Valid(A.query_single{cs, pr}, Q.names(p), procs), m: Maybe<&2, A.CypherProjection>, hm: {QE.query_projection(pr, cs, procs) == m : Maybe<&2, A.CypherProjection>}, +db: R.CypherDatabase, +rows: Rows(), hcl: Q.Clauses<cs, Nil{}, db0, p, procs, [[]], Q.goes{db, rows}>) -> Q.Returned.go(m, SCOPE(cs), db, p, rows, Q.answer_of(QE.finish_query_projection(~QE.subquery_hook_5, m, QE.cypher_query_state{db, rows}, p, SCOPE(cs)))):
  match m:
    case None{}:
      {==}
    case Some{x}:
      ret(cs, pr, db0, p, procs, db, rows, x, hg, hv, hcl, hm)

def ret_case(~ret: RS.ReturnStep(), ~cs: CS(), ~pr: Maybe<&2, A.CypherProjection>, ~db0: R.CypherDatabase, ~p: S.Row(), ~procs: Procs(), ~hg: {S.graph_ok(db0) == True{} : Bool}, ~hv: Q.Valid(A.query_single{cs, pr}, Q.names(p), procs), r: OUT(), hcl: Q.Clauses<cs, Nil{}, db0, p, procs, [[]], RS.out_step(r)>) -> Q.Returned(QE.query_projection(pr, cs, procs), SCOPE(cs), RS.out_step(r), p, Q.answer_of(R.eval_bind(QE.CypherClausesOut, QE.CypherQueryResult, r, FIN(QE.query_projection(pr, cs, procs), cs, p)))):
  match r:
    case R.eval_error{_}:
      {==}
    case R.eval_ok{QE.clauses_out{QE.cypher_query_state{+db1, +rows1}, _}}:
      ret_go(~ret, ~cs, ~pr, ~db0, ~p, ~procs, ~hg, ~hv, QE.query_projection(pr, cs, procs), {==}, db1, rows1, hcl)

def means_single(~upd: RS.UpdateStep(), ~sub: RS.SubqueryStep(), ~mat: RS.MatchStep(), ~man: RS.MandatoryStep(), ~unw: RS.UnwindStep(), ~wit: RS.WithStep(), ~cal: RS.CallStep(), ~same_law: RS.UnwindCapSame(), ~ret: RS.ReturnStep(), ~cs: CS(), ~pr: Maybe<&2, A.CypherProjection>, ~db: R.CypherDatabase, ~p: S.Row(), ~procs: Procs(), ~hg: {S.graph_ok(db) == True{} : Bool}, ~hv: Q.Valid(A.query_single{cs, pr}, Q.names(p), procs)) -> Q.SingleMeans(cs, pr, db, p, procs, Q.answer_of(QE.eval_single_query(A.query_single{cs, pr}, db, p, procs))):
  (RS.out_step(GO(cs, db, [Nil{}], R.database_fresh_id(db), p, procs)), (
    clauses_right(~upd, ~sub, ~mat, ~man, ~unw, ~wit, ~cal, ~same_law, ~cs, ~pr, ~db, ~p, ~procs, ~hg, ~hv, cs, Nil{}, Nil{}, db, [Nil{}], R.database_fresh_id(db), {==}, RS.ran_start{{==}, {==}, {==}, {==}, {==}}),
    ret_case(~ret, ~cs, ~pr, ~db, ~p, ~procs, ~hg, ~hv, GO(cs, db, [Nil{}], R.database_fresh_id(db), p, procs), clauses_right(~upd, ~sub, ~mat, ~man, ~unw, ~wit, ~cal, ~same_law, ~cs, ~pr, ~db, ~p, ~procs, ~hg, ~hv, cs, Nil{}, Nil{}, db, [Nil{}], R.database_fresh_id(db), {==}, RS.ran_start{{==}, {==}, {==}, {==}, {==}}))))

# --- UNION, from what its branches mean -----------------------------------------------------------

def branch_means(~upd: RS.UpdateStep(), ~sub: RS.SubqueryStep(), ~mat: RS.MatchStep(), ~man: RS.MandatoryStep(), ~unw: RS.UnwindStep(), ~wit: RS.WithStep(), ~cal: RS.CallStep(), ~same_law: RS.UnwindCapSame(), ~ret: RS.ReturnStep(), ~p: S.Row(), ~procs: Procs(), b: A.CypherQuery, +d: R.CypherDatabase, hgd: {S.graph_ok(d) == True{} : Bool}, hvb: RS.ValidBranch(b, Q.names(p), procs)) -> Q.BranchMeans(b, d, p, procs, Q.answer_of(QE.eval_single_query(b, d, p, procs))):
  match b:
    case A.query_single{+cs, +pr}:
      means_single(~upd, ~sub, ~mat, ~man, ~unw, ~wit, ~cal, ~same_law, ~ret, ~cs, ~pr, ~d, ~p, ~procs, ~hgd, ~hvb)
    case A.query_union{_, _}:
      match hvb:

def means_union(~upd: RS.UpdateStep(), ~sub: RS.SubqueryStep(), ~mat: RS.MatchStep(), ~man: RS.MandatoryStep(), ~unw: RS.UnwindStep(), ~wit: RS.WithStep(), ~cal: RS.CallStep(), ~same_law: RS.UnwindCapSame(), ~ret: RS.ReturnStep(), ~vb: RS.BranchValid(), ~uni: RS.UnionStep(), ~bs: List<&2, A.CypherQuery>, ~all: Bool, ~db: R.CypherDatabase, ~p: S.Row(), ~procs: Procs(), ~hg: {S.graph_ok(db) == True{} : Bool}, ~hv: Q.Valid(A.query_union{bs, all}, Q.names(p), procs)) -> Q.Union(bs, all, db, p, procs, Q.answer_of(QE.eval_query(A.query_union{bs, all}, db, p, procs))):
  uni(bs, all, db, p, procs, hg, hv, +b => +d => hin => hgd => branch_means(~upd, ~sub, ~mat, ~man, ~unw, ~wit, ~cal, ~same_law, ~ret, ~p, ~procs, b, d, hgd, vb(bs, all, b, p, procs, hv, hin)))

def means(~upd: RS.UpdateStep(), ~sub: RS.SubqueryStep(), ~mat: RS.MatchStep(), ~man: RS.MandatoryStep(), ~unw: RS.UnwindStep(), ~wit: RS.WithStep(), ~cal: RS.CallStep(), ~same_law: RS.UnwindCapSame(), ~ret: RS.ReturnStep(), ~vb: RS.BranchValid(), ~uni: RS.UnionStep(), q: A.CypherQuery, +db: R.CypherDatabase, +p: S.Row(), +procs: Procs(), +hg: {S.graph_ok(db) == True{} : Bool}, hv: Q.Valid(q, Q.names(p), procs)) -> Q.Means(q, db, p, procs, Q.answer_of(QE.eval_query_default(q, db, p, procs))):
  match q:
    case A.query_single{+cs, +pr}:
      means_single(~upd, ~sub, ~mat, ~man, ~unw, ~wit, ~cal, ~same_law, ~ret, ~cs, ~pr, ~db, ~p, ~procs, ~hg, ~hv)
    case A.query_union{+bs, +all}:
      means_union(~upd, ~sub, ~mat, ~man, ~unw, ~wit, ~cal, ~same_law, ~ret, ~vb, ~uni, ~bs, ~all, ~db, ~p, ~procs, ~hg, ~hv)

# --- The law -----------------------------------------------------------------------------------------

def right_checked(~upd: RS.UpdateStep(), ~sub: RS.SubqueryStep(), ~mat: RS.MatchStep(), ~man: RS.MandatoryStep(), ~unw: RS.UnwindStep(), ~wit: RS.WithStep(), ~cal: RS.CallStep(), ~same_law: RS.UnwindCapSame(), ~ret: RS.ReturnStep(), ~vb: RS.BranchValid(), ~uni: RS.UnionStep(), ~chk: RS.CheckedValid(), ~rfs: RS.RefusedInvalid(), checked: R.CypherEval<Bool>, +q: A.CypherQuery, +db: R.CypherDatabase, +p: S.Row(), +procs: Procs(), +hg: {S.graph_ok(db) == True{} : Bool}, +hc: {SEM.check_query(q, p, procs) == checked : R.CypherEval<Bool>}) -> Q.Right(q, db, p, procs, Q.run_checked(checked, q, db, p, procs)):
  match checked:
    case R.eval_error{+e}:
      Inr{(rfs(q, p, procs, e, hc), (R.error_category(e), {==}))}
    case R.eval_ok{+b}:
      Inl{(chk(q, p, procs, b, hc), means(~upd, ~sub, ~mat, ~man, ~unw, ~wit, ~cal, ~same_law, ~ret, ~vb, ~uni, q, db, p, procs, hg, chk(q, p, procs, b, hc)))}

# SpecLaws.run_right, given the open steps of SpecRunSteps: once each is
# proved, run_right is right_given applied to them
def right_given(~upd: RS.UpdateStep(), ~sub: RS.SubqueryStep(), ~mat: RS.MatchStep(), ~man: RS.MandatoryStep(), ~unw: RS.UnwindStep(), ~wit: RS.WithStep(), ~cal: RS.CallStep(), ~same_law: RS.UnwindCapSame(), ~ret: RS.ReturnStep(), ~vb: RS.BranchValid(), ~uni: RS.UnionStep(), ~chk: RS.CheckedValid(), ~rfs: RS.RefusedInvalid(), +q: A.CypherQuery, +db: R.CypherDatabase, +p: S.Row(), +procs: Procs(), +hg: {S.graph_ok(db) == True{} : Bool}) -> Q.Right(q, db, p, procs, Q.run(q, db, p, procs)):
  right_checked(~upd, ~sub, ~mat, ~man, ~unw, ~wit, ~cal, ~same_law, ~ret, ~vb, ~uni, ~chk, ~rfs, SEM.check_query(q, p, procs), q, db, p, procs, hg, {==})
