# The rules of SpecValid.bend, decided by a walk written from them, against
# the static check (Semantic.check_query), on every query of the official TCK
# (TckCases.bend, written by tools/spec_valid_cases.py) and on generated ones.
# Expressions are decided by Semantic.sx, which SpecStaticLaws proves decides
# SpecStatic's rules. Compile and run (bend SpecValidTest.bend -o t && ./t):
# the answer is (queries parsed, valid, disagreements), then the
# disagreements' texts.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Tokens.bend as T
import ./Parser.bend as P
import ./QueryParser.bend as QP
import ./StaticTypes.bend as ST
import ./ProcedureEval.bend as PE
import ./Semantic.bend as SEM
import ./SpecValid.bend as SV
import ./TckCases.bend as TC

def Scope() -> Data:
  List<&2, ST.SVar>

def typed(+s: Scope(), +a: ST.SAgg, e: A.CypherExpr) -> Bool:
  SV.is_ok(SEM.sx(Some{e}, s, SEM.read_value{}, a))

def type_in(r: R.CypherEval<ST.SType>) -> ST.SType:
  match r:
    case R.eval_ok{t}: t
    case R.eval_error{_}: ST.st_any{}

def type_of(+s: Scope(), +a: ST.SAgg, e: A.CypherExpr) -> ST.SType:
  type_in(SEM.sx(Some{e}, s, SEM.read_value{}, a))

def where_ok(+s: Scope(), m: Maybe<&2, A.CypherExpr>) -> Bool:
  match m:
    case None{}: True{}
    case Some{e}: SV.is_ok(SEM.sx_test(SEM.sx(Some{e}, s, SEM.read_test{}, ST.sagg_forbidden{})))

def when(c: Bool, +m: Maybe<&2, Scope()>) -> Maybe<&2, Scope()>:
  match c:
    case True{}: m
    case False{}: None{}

# --- names of a pattern (rules BindEnd .. PathNew) ---

def node_ok(found: Maybe<&2, ST.SType>, mode: SEM.SMode, d: Bool, one: Bool) -> Bool:
  match found:
    case None{}: True{}
    case Some{t}:
      match mode:
        case SEM.smode_match{}: ST.holds_node(t)
        case SEM.smode_create{}: Bool.and(Bool.not(Bool.or(d, one)), ST.holds_node(t))

def rel_ok(found: Maybe<&2, ST.SType>, mode: SEM.SMode, +x: String, v: Bool, +l: List<&2, String>) -> Bool:
  match found:
    case None{}: True{}
    case Some{t}:
      match mode:
        case SEM.smode_match{}:
          match v:
            case True{}: ST.holds_rels(t)
            case False{}: Bool.and(Bool.not(List.contains(~String, ~String.eq, l, x)), ST.holds_rel(t))
        case SEM.smode_create{}: False{}

def dbinds(items: List<&2, SEM.SBind>, +mode: SEM.SMode, +s: Scope(), +l: List<&2, String>) -> Maybe<&2, Scope()>:
  match items:
    case Nil{}:
      Some{s}
    case SEM.sb_node{+x, d, one} <> rest:
      +new = Maybe.is_none(&2, ST.SType, ST.scope_get(x, s))
      when(node_ok(ST.scope_get(x, s), mode, d, one), dbinds(rest, mode, Bool.pick(Scope(), new, ST.svar{x, ST.st_node{}} <> s, s), l))
    case SEM.sb_rel{+x, +v} <> rest:
      +new = Maybe.is_none(&2, ST.SType, ST.scope_get(x, s))
      when(rel_ok(ST.scope_get(x, s), mode, x, v, l), dbinds(rest, mode, Bool.pick(Scope(), new, ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, s), x <> l))
    case SEM.sb_path{+x} <> rest:
      when(Maybe.is_none(&2, ST.SType, ST.scope_get(x, s)), dbinds(rest, mode, ST.svar{x, ST.st_path{}} <> s, l))

def ddeletes(es: List<&2, A.CypherExpr>, +s: Scope()) -> Bool:
  match es:
    case Nil{}: True{}
    case +e <> rest:
      Bool.and(Bool.and(typed(s, ST.sagg_forbidden{}, e), ST.deletable(type_of(s, ST.sagg_forbidden{}, e))), ddeletes(rest, s))

# --- projections ---

def dcolumn(star: Bool, +item: A.CypherReturnItem, +s: Scope(), more: Maybe<&2, Scope()>) -> Maybe<&2, Scope()>:
  match star more:
    case True{} _:
      more
    case False{} Some{cols}:
      when(typed(s, ST.sagg_allowed{}, SEM.item_expr(item)), Some{ST.svar{SEM.item_column(item), type_of(s, ST.sagg_allowed{}, SEM.item_expr(item))} <> cols})
    case False{} None{}:
      None{}

def dcolumns(items: List<&2, A.CypherReturnItem>, +s: Scope()) -> Maybe<&2, Scope()>:
  match items:
    case Nil{}:
      Some{Nil{}}
    case +item <> rest:
      dcolumn(SEM.item_is_star(item), item, s, dcolumns(rest, s))

def dorders(es: List<&2, A.CypherExpr>, +s: Scope(), +pairs: List<&2, SEM.SPair>, +keys: List<&2, String>, +g: Bool) -> Bool:
  match es:
    case Nil{}: True{}
    case +e <> rest:
      Bool.and(
        Bool.and(Bool.not(SV.misplaced_aggregation(g, e)), Bool.and(typed(s, SV.agg_flag(g), SEM.rewrite_projected(e, pairs, True{})), SV.groups(g, keys, e))),
        dorders(rest, s, pairs, keys, g)
      )

def dproj_go(cols: Maybe<&2, Scope()>, +s: Scope(), +distinct: Bool, +items: List<&2, A.CypherReturnItem>, +w: Maybe<&2, A.CypherExpr>, +order: List<&2, A.CypherSortItem>, +skip: Maybe<&2, A.CypherExpr>, +limit: Maybe<&2, A.CypherExpr>, +is_with: Bool) -> Maybe<&2, Scope()>:
  match cols:
    case None{}:
      None{}
    case Some{+cols}:
      +agg = SEM.items_have_aggregate(items)
      +post = SV.after(SEM.items_have_star(items), s, cols)
      +vis = SV.visible(agg, distinct, post, s)
      +pairs = SEM.item_pairs(items)
      when(
        Bool.and(Bool.not(SV.ambiguous(agg, items)),
        Bool.and(dorders(SEM.order_exprs(order), vis, pairs, List.append(&2, String, SEM.grouping_keys(items), SEM.scope_names(post)), agg),
        Bool.and(SV.count_ok(skip),
        Bool.and(SV.count_ok(limit),
        Bool.and(where_ok(vis, SV.where_of(pairs, w)),
        Bool.and(Bool.not(SV.unaliased(is_with, items)), Bool.not(SV.duplicate_columns(items)))))))),
        Some{post}
      )

def dproj(+s: Scope(), pr: A.CypherProjection, +is_with: Bool) -> Maybe<&2, Scope()>:
  match pr:
    case A.cypher_projection{+distinct, +items, +w, +order, +skip, +limit}:
      when(Bool.not(SV.star_of_nothing(is_with, items, s)), dproj_go(dcolumns(items, s), s, distinct, items, w, order, skip, limit, is_with))

# --- calls ---

def dargs(es: List<&2, A.CypherExpr>, types: List<&2, String>, +s: Scope()) -> Bool:
  match es types:
    case Nil{} _:
      True{}
    case e <> rest Nil{}:
      Bool.and(typed(s, ST.sagg_forbidden{}, e), dargs(rest, Nil{}, s))
    case +e <> rest d <> ds:
      Bool.and(Bool.and(typed(s, ST.sagg_forbidden{}, e), SEM.type_accepts(d, type_of(s, ST.sagg_forbidden{}, e))), dargs(rest, ds, s))

def darguments(i: Bool, +params: List<&2, String>, +s: Scope(), +ins: List<&2, String>, +types: List<&2, String>, +es: List<&2, A.CypherExpr>) -> Bool:
  match i:
    case True{}:
      Bool.not(SEM.names_missing(ins, params))
    case False{}:
      Bool.and(Nat.is_eq(List.length(&2, A.CypherExpr, es), List.length(&2, String, ins)), dargs(es, types, s))

def dcall_found(found: Maybe<&2, PE.CypherProcedure>, +params: List<&2, String>, +standalone: Bool, +s: Scope(), +es: List<&2, A.CypherExpr>, +yields: List<&2, A.CypherYieldItem>, +w: Maybe<&2, A.CypherExpr>) -> Maybe<&2, Scope()>:
  match found:
    case None{}:
      None{}
    case Some{+p}:
      +names = SV.yielded(yields, p)
      when(
        Bool.and(Bool.not(Bool.and(Bool.and(Bool.not(standalone), SEM.yields_none(yields)), Bool.not(SEM.yields_none_outputs(SV.outputs(p))))),
        Bool.and(SEM.yields_known(yields, SV.outputs(p)),
        Bool.and(darguments(SV.implicit(es), params, s, SV.inputs(p), SV.input_types(p), es),
        Bool.and(Bool.not(SV.rebinds(names, s)), where_ok(SEM.names_svars(names, s), w))))),
        Some{SEM.names_svars(names, s)}
      )

def dcall(ctx: SEM.SCtx, +s: Scope(), call: A.CypherProcedureCall) -> Maybe<&2, Scope()>:
  match ctx:
    case SEM.sctx{+params, procs, +standalone}:
      match call:
        case A.cypher_procedure_call{+ns, +name, +es, +yields, +w}:
          when(
            Bool.and(Bool.or(standalone, Bool.not(SV.implicit(es))), Bool.or(standalone, Bool.not(SV.yields_all(yields)))),
            dcall_found(PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, standalone, s, es, yields, w)
          )

# --- clauses and subqueries: one walk over tasks (fuel: a test only) ---

type Task is Data:
  # the clauses left, from s
  t_clauses{n: Nat, ctx: SEM.SCtx, s: List<&2, ST.SVar>, cs: List<&2, A.CypherQueryClause>}
  # a subquery's branches left, the first one's post
  # updates left, from s
  t_updates{s: List<&2, ST.SVar>, us: List<&2, A.CypherUpdatingClause>}
  t_branches{n: Nat, ctx: SEM.SCtx, outer: List<&2, ST.SVar>, qs: List<&2, A.CypherQuery>, first: Maybe<&2, Maybe<&2, List<&2, ST.SVar>>>}

def pred(n: Nat) -> Maybe<&2, Nat>:
  match n:
    case 0n: None{}
    case 1n+m: Some{m}

def with_nat(m: Maybe<&2, Nat>, k: Nat -> Maybe<&2, Scope()>) -> Maybe<&2, Scope()>:
  match m:
    case None{}: None{}
    case Some{n}: k(n)

def with_query(m: Maybe<&2, A.CypherQuery>, k: A.CypherQuery -> Maybe<&2, Scope()>) -> Maybe<&2, Scope()>:
  match m:
    case None{}: None{}
    case Some{q}: k(q)

def with_post(m: Maybe<&2, Maybe<&2, Scope()>>, k: Maybe<&2, Scope()> -> Maybe<&2, Scope()>) -> Maybe<&2, Scope()>:
  match m:
    case None{}: None{}
    case Some{p}: k(p)

def then_scope(m: Maybe<&2, Scope()>, k: Scope() -> Maybe<&2, Scope()>) -> Maybe<&2, Scope()>:
  match m:
    case None{}: None{}
    case Some{s}: k(s)

def some_post(m: Maybe<&2, Scope()>) -> Maybe<&2, Maybe<&2, Scope()>>:
  match m:
    case None{}: None{}
    case Some{post}: Some{Some{post}}

def opt_post(pr: Maybe<&2, A.CypherProjection>, +s1: Scope()) -> Maybe<&2, Maybe<&2, Scope()>>:
  match pr:
    case None{}: Some{None{}}
    case Some{p}:
      some_post(dproj(s1, p, False{}))

def join_end(first: Maybe<&2, Maybe<&2, Scope()>>, +outer: Scope()) -> Maybe<&2, Scope()>:
  match first:
    case None{}: Some{outer}
    case Some{None{}}: Some{outer}
    case Some{Some{+cols}}:
      when(Bool.not(SEM.names_bound_in(SEM.scope_names(cols), outer)), Some{List.append(&2, ST.SVar, cols, outer)})

def clause_step(+s: Scope(), +n: Nat, +ctx: SEM.SCtx, c: A.CypherQueryClause) -> Maybe<&2, Scope()>:
  match c:
    case A.clause_reading{A.clause_match{_, +p, w}}:
      +out = dbinds(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{})
      when(typed(s, ST.sagg_forbidden{}, A.expr_exists{p}), then_scope(out, +o => when(where_ok(o, w), Some{o})))
    case A.clause_reading{A.clause_mandatory_match{+p, w}}:
      +out = dbinds(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{})
      when(typed(s, ST.sagg_forbidden{}, A.expr_exists{p}), then_scope(out, +o => when(where_ok(o, w), Some{o})))
    case A.clause_reading{A.clause_unwind{+e, +x}}:
      when(Bool.and(typed(s, ST.sagg_forbidden{}, e), Maybe.is_none(&2, ST.SType, ST.scope_get(x, s))), Some{ST.svar{x, ST.st_elem(type_of(s, ST.sagg_forbidden{}, e))} <> s})
    case A.clause_reading{A.clause_with{pr}}:
      dproj(s, pr, True{})
    case A.clause_reading{A.clause_call{call}}:
      dcall(ctx, s, call)
    case A.clause_reading{A.clause_subquery{_}}:
      None{}
    case A.clause_updating{_}:
      None{}

def update_step(+s: Scope(), u: A.CypherUpdatingClause) -> Maybe<&2, Scope()>:
  match u:
    case A.clause_create{+p}:
      then_scope(dbinds(SEM.pattern_binds(p), SEM.smode_create{}, s, Nil{}), +o => when(Bool.and(SV.creatable(True{}, SEM.pattern_rels(p)), typed(o, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)})), Some{o}))
    case A.clause_merge{+p, +actions}:
      then_scope(dbinds(SEM.pattern_binds(p), SEM.smode_create{}, s, Nil{}), +o => when(Bool.and(SV.creatable(False{}, SEM.pattern_rels(p)), Bool.and(typed(o, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}), typed(o, ST.sagg_forbidden{}, A.expr_list{SEM.merge_action_exprs(actions)}))), Some{o}))
    case A.clause_set{items}:
      when(typed(s, ST.sagg_forbidden{}, A.expr_list{SEM.set_item_exprs(items)}), Some{s})
    case A.clause_remove{items}:
      when(typed(s, ST.sagg_forbidden{}, A.expr_list{SEM.remove_item_exprs(items)}), Some{s})
    case A.clause_delete{_, es}:
      when(ddeletes(es, s), Some{s})
    case A.clause_foreach{_, _, _}:
      None{}

def dec(fuel: List<&2, Unit>, task: Task) -> Maybe<&2, Scope()>:
  match fuel:
    case Nil{}:
      None{}
    case _ <> +f:
      match task:
        case t_clauses{n, ctx, s, Nil{}}:
          Some{s}
        case t_clauses{+n, +ctx, +s, A.clause_reading{A.clause_subquery{tokens}} <> +rest}:
          with_nat(pred(n), m => with_query(SEM.sub_parse(tokens), q =>
            then_scope(dec(f, t_branches{m, ctx, s, SV.branches_of(q), None{}}), s1 => dec(f, t_clauses{n, ctx, s1, rest}))))
        case t_clauses{+n, +ctx, +s, A.clause_updating{u} <> +rest}:
          then_scope(dec(f, t_updates{s, [u]}), s1 => dec(f, t_clauses{n, ctx, s1, rest}))
        case t_updates{s, Nil{}}:
          Some{s}
        case t_updates{+s, A.clause_foreach{+x, +e, us} <> rest}:
          when(typed(s, ST.sagg_forbidden{}, e),
            then_scope(dec(f, t_updates{ST.svar{x, ST.st_elem(type_of(s, ST.sagg_forbidden{}, e))} <> s, us}), inner => dec(f, t_updates{s, rest})))
        case t_updates{+s, +u <> rest}:
          then_scope(update_step(s, u), s1 => dec(f, t_updates{s1, rest}))
        case t_clauses{+n, +ctx, +s, +c <> +rest}:
          then_scope(clause_step(s, n, ctx, c), s1 => dec(f, t_clauses{n, ctx, s1, rest}))
        case t_branches{n, ctx, +outer, Nil{}, first}:
          join_end(first, outer)
        case t_branches{+n, +ctx, +outer, A.query_single{+cs, +pr} <> +qs, +first}:
          then_scope(dec(f, t_clauses{n, ctx, SV.start(cs, outer), cs}), s1 => with_post(opt_post(pr, s1), +post =>
            when(SEM.sub_agrees(first, post), dec(f, t_branches{n, ctx, outer, qs, SEM.sub_keep(first, post)}))))
        case t_branches{_, _, _, A.query_union{_, _} <> _, _}:
          None{}

def units(n: Nat) -> List<&2, Unit>:
  match n:
    case 0n: Nil{}
    case 1n+m: Unit{} <> units(m)

def fuel() -> List<&2, Unit>:
  units(2000n)

# a query's columns, if it is valid (None: not valid)
def cols_of(+p: A.CypherProjection, m: Maybe<&2, Scope()>) -> Maybe<&2, Maybe<&2, List<&2, String>>>:
  match m:
    case None{}: None{}
    case Some{+post}: Some{SV.columns_of(SEM.projection_has_star(p), post)}

def returns(pr: Maybe<&2, A.CypherProjection>, m: Maybe<&2, Scope()>) -> Maybe<&2, Maybe<&2, List<&2, String>>>:
  match pr m:
    case _ None{}: None{}
    case None{} Some{_}: Some{None{}}
    case Some{+p} Some{+s1}: cols_of(p, dproj(s1, p, False{}))

def dsingle(+n: Nat, +ctx: SEM.SCtx, cs: List<&2, A.CypherQueryClause>, pr: Maybe<&2, A.CypherProjection>) -> Maybe<&2, Maybe<&2, List<&2, String>>>:
  returns(pr, dec(fuel(), t_clauses{n, ctx, Nil{}, cs}))

def union_go(m: Maybe<&2, Maybe<&2, List<&2, String>>>, +prev: Maybe<&2, List<&2, String>>, k: Maybe<&2, List<&2, String>> -> Bool) -> Bool:
  match m:
    case None{}: False{}
    case Some{+cols}: Bool.and(SEM.columns_match(prev, cols), k(cols))

def dunion(qs: List<&2, A.CypherQuery>, +n: Nat, +ctx: SEM.SCtx, +prev: Maybe<&2, List<&2, String>>) -> Bool:
  match qs:
    case Nil{}: True{}
    case A.query_single{cs, pr} <> rest:
      union_go(dsingle(n, ctx, cs, pr), prev, cols => dunion(rest, n, ctx, cols))
    case A.query_union{_, _} <> _: False{}

def dquery(+n: Nat, +ctx: SEM.SCtx, q: A.CypherQuery) -> Bool:
  match q:
    case A.query_single{cs, pr}:
      Maybe.is_some(&2, Maybe<&2, List<&2, String>>, dsingle(n, ctx, cs, pr))
    case A.query_union{qs, _}:
      dunion(qs, n, ctx, None{})

# the rules' verdict on a query
def decide(+q: A.CypherQuery, params: List<&2, R.CypherBinding>, procs: List<&2, PE.CypherProcedure>) -> Bool:
  Bool.and(SV.ends_well(q), dquery(5n, SV.ctx_of(q, SEM.binding_names(params), procs), q))

def checked(r: R.CypherEval<Bool>) -> Bool:
  match r:
    case R.eval_ok{_}: True{}
    case R.eval_error{_}: False{}

type Tally is Data:
  tally{parsed: U32, valid: U32, wrong: List<&2, String>}

def one(+text: String, parsed: P.CypherParse<A.CypherQuery>, +params: List<&2, R.CypherBinding>, +procs: List<&2, PE.CypherProcedure>, acc: Tally) -> Tally:
  match parsed acc:
    case P.parse_error{_, _} _:
      acc
    case P.parse_ok{+q, _} tally{n, +v, +w}:
      +d = decide(q, params, procs)
      +c = checked(SEM.check_query(q, params, procs))
      tally{(n + 1 : U32), Bool.pick(U32, c, (v + 1 : U32), v), Bool.pick(List<&2, String>, Bool.not(Bool.xor(d, c)), w, (Bool.pick(String, d, "rules yes, check no: ", "rules no, check yes: ") ++ text) <> w)}

def run_cases(cs: List<&2, TC.Case>, acc: Tally) -> Tally:
  match cs:
    case Nil{}:
      acc
    case TC.case_of{+text, params, procs} <> rest:
      run_cases(rest, one(text, QP.parse_query_text(text), params, procs, acc))

def run_chunks(cs: List<&2, List<&2, TC.Case>>, acc: Tally) -> Tally:
  match cs:
    case Nil{}: acc
    case c <> rest: run_chunks(rest, run_cases(c, acc))

def show(t: Tally) -> String:
  match t:
    case tally{n, v, +w}:
      "(" ++ U32.show(n) ++ ", " ++ U32.show(v) ++ ", " ++ U32.show(U32.from_nat(List.length(&2, String, w))) ++ ")\n" ++ String.join(w, "\n")

def main() -> String:
  show(run_chunks(TC.chunks(), tally{0, 0, Nil{}})) ++ "\n--- generated\n" ++ show(run_chunks(TC.generated(), tally{0, 0, Nil{}}))
