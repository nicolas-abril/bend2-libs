# SpecQuery.bend's clause relations against the evaluator, clause by clause:
# for every query and small graph below, the query's clauses are run one at a
# time by the evaluator (QE.eval_query_clauses_go on that clause alone, so no
# row cap), and each step is judged by a Boolean version of its relation in
# SpecQuery (MatchClause, UnwindClause, WithClause, Returned, Union), the rows
# it starts from being those the evaluator handed on. MATCH's matches are the
# matcher's (SpecLaws.match_right, taken as given: SpecMatchTest tests it).
# A step whose expressions have no meaning (Outcome.undefined) is skipped, and
# so is a projection with aggregation, CALL and updates (not written yet).
# Run it compiled: it answers how many steps were judged, skipped, wrong, and
# the first wrong ones.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Parser.bend as P
import ./QueryParser.bend as QP
import ./QueryEval.bend as QE
import ./PatternEval.bend as PE
import ./ProjectionEval.bend as PRJ
import ./Formal.bend as F
import ./Outcome.bend as O
import ./Spec.bend as S
import ./SpecQuery.bend as Q
import ./Word64.bend as W
import ./SpecBase.bend as B

def Rows() -> Data:
  List<&2, S.Row()>

# --- Rows as bags, compared by equivalence ------------------------------------------

def row_eq(+a: S.Row(), +b: S.Row()) -> Bool:
  Bool.and(Bool.and(S.labels_in(S.dom(a), S.dom(b)), S.labels_in(S.dom(b), S.dom(a))), Q.same_cols(S.dom(a), a, b))

def take.go(hit: Bool, +row: S.Row(), +rest: Rows(), later: Maybe<&2, Rows()>) -> Maybe<&2, Rows()>:
  match hit later:
    case True{} _:
      Some{rest}
    case False{} None{}:
      None{}
    case False{} Some{left}:
      Some{row <> left}

def take(+r: S.Row(), rows: Rows()) -> Maybe<&2, Rows()>:
  match rows:
    case Nil{}:
      None{}
    case +x <> +rest:
      take.go(row_eq(r, x), x, rest, take(r, rest))

def bag_less(xs: Rows(), ys: Maybe<&2, Rows()>) -> Maybe<&2, Rows()>:
  match xs ys:
    case _ None{}:
      None{}
    case Nil{} Some{left}:
      Some{left}
    case x <> rest Some{left}:
      bag_less(rest, take(x, left))

def empty(m: Maybe<&2, Rows()>) -> Bool:
  match m:
    case Some{Nil{}}:
      True{}
    case _:
      False{}

def bag_eq(xs: Rows(), ys: Rows()) -> Bool:
  empty(bag_less(xs, Some{ys}))

def is_some(m: Maybe<&2, Rows()>) -> Bool:
  match m:
    case Some{_}:
      True{}
    case None{}:
      False{}

# xs is a sub-bag of ys
def sub_bag(xs: Rows(), ys: Rows()) -> Bool:
  is_some(bag_less(xs, Some{ys}))

# --- What a step may give -----------------------------------------------------------

# the rows it must give (as a bag), the categories it may fail with instead
# (when any, it must fail), whether some meaning is undefined
type Exp is Data:
  exp{rows: Rows(), errs: List<&2, String>, unknown: Bool}

def ok(rows: Rows()) -> Exp:
  exp{rows, Nil{}, False{}}

def err(c: String) -> Exp:
  exp{Nil{}, [c], False{}}

def unk() -> Exp:
  exp{Nil{}, Nil{}, True{}}

def join(a: Exp, b: Exp) -> Exp:
  match a b:
    case exp{r1, e1, u1} exp{r2, e2, u2}:
      exp{List.append(&2, S.Row(), r1, r2), List.append(&2, String, e1, e2), Bool.or(u1, u2)}

def has(+c: String, cs: List<&2, String>) -> Bool:
  S.has_label(c, cs)

type Tally is Data:
  tally{judged: U32, skipped: U32, wrong: U32, first: List<&2, String>}

def note(t: Tally, +verdict: U32, +text: String) -> Tally:
  match t:
    case tally{+j, +s, +w, +first}:
      Bool.pick(Tally, U32.is_eq(verdict, 0), tally{(j + 1 : U32), s, w, first},
        Bool.pick(Tally, U32.is_eq(verdict, 1), tally{j, (s + 1 : U32), w, first},
          tally{(j + 1 : U32), s, (w + 1 : U32), Bool.pick(List<&2, String>, U32.is_lt(U32.from_nat(List.length(&2, String, first)), 400), text <> first, first)}))

# 0: right, 1: skipped, 2: wrong
def judge(e: Exp, got: R.CypherEval<Rows()>) -> U32:
  match e got:
    case exp{_, _, True{}} _:
      1
    case exp{_, cs, False{}} R.eval_error{x}:
      Bool.pick(U32, has(R.error_category(x), cs), 0, 2)
    case exp{rows, Nil{}, False{}} R.eval_ok{rs}:
      Bool.pick(U32, bag_eq(rs, rows), 0, 2)
    case exp{_, _ <> _, False{}} R.eval_ok{_}:
      2

# --- Conditions -----------------------------------------------------------------------

# what a WHERE does to a row: keeps it, drops it, fails, or has no meaning
def where_exp(o: O.Outcome, +r: S.Row()) -> Exp:
  match o:
    case O.gives{A.cypher_bool{True{}}}:
      ok([r])
    case O.gives{A.cypher_bool{False{}}}:
      ok(Nil{})
    case O.gives{A.cypher_null{}}:
      ok(Nil{})
    case O.gives{_}:
      err("TypeError")
    case O.fails{c}:
      err(c)
    case O.undefined{}:
      unk()

def filter_by(+e: A.CypherExpr, +db: R.CypherDatabase, +p: S.Row(), rows: Rows()) -> Exp:
  match rows:
    case Nil{}:
      ok(Nil{})
    case +r <> rest:
      join(where_exp(Q.test(e, db, r, p), r), filter_by(e, db, p, rest))

def filter(w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), rows: Rows()) -> Exp:
  match w:
    case None{}:
      ok(rows)
    case Some{e}:
      filter_by(e, db, p, rows)

# --- MATCH ---------------------------------------------------------------------------------

def null_row(names: List<&2, String>, +u: S.Row()) -> S.Row():
  match names:
    case Nil{}:
      u
    case +a <> rest:
      null_row(rest, Bool.pick(S.Row(), S.has_label(a, S.dom(u)), u, R.cypher_binding{a, A.cypher_null{}} <> u))

def optional_exp(optional: Bool, mandatory: Bool, +pattern: A.CypherPattern, +u: S.Row(), e: Exp) -> Exp:
  match e:
    case exp{Nil{}, Nil{}, False{}}:
      Bool.pick(Exp, optional, ok([null_row(S.parts_free(Q.parts_of(pattern)), u)]), Bool.pick(Exp, mandatory, err("EntityNotFound"), ok(Nil{})))
    case other:
      other

def shortest_exp(+pattern: A.CypherPattern, e: Exp) -> Exp:
  match e:
    case exp{rows, errs, unknown}:
      exp{PE.drop_hidden_names(PE.with_hidden_names(pattern), PE.keep_shortest(PE.with_hidden_names(pattern), rows)), errs, unknown}

def matches_exp(+pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), ms: R.CypherEval<Rows()>) -> Exp:
  match ms:
    case R.eval_error{x}:
      err(R.error_category(x))
    case R.eval_ok{rows}:
      shortest_exp(pattern, filter(where_expr, db, p, rows))

def match_exp(+pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>, +optional: Bool, +mandatory: Bool, +db: R.CypherDatabase, +p: S.Row(), rows: Rows()) -> Exp:
  match rows:
    case Nil{}:
      ok(Nil{})
    case +u <> rest:
      join(optional_exp(optional, mandatory, pattern, u, matches_exp(pattern, where_expr, db, p, PE.match_pattern(PE.with_hidden_names(pattern), db, u, p))), match_exp(pattern, where_expr, optional, mandatory, db, p, rest))

# --- UNWIND --------------------------------------------------------------------------------

def bind_all(+x: String, items: List<&2, A.CypherValue>, +u: S.Row()) -> Rows():
  match items:
    case Nil{}:
      Nil{}
    case v <> rest:
      (R.cypher_binding{x, v} <> u) <> bind_all(x, rest, u)

def unwound(+x: String, v: A.CypherValue, +u: S.Row()) -> Exp:
  match v:
    case A.cypher_list{items}:
      ok(bind_all(x, items, u))
    case A.cypher_null{}:
      ok(Nil{})
    case _:
      ok([R.cypher_binding{x, v} <> u])

def unwind_of(o: O.Outcome, +x: String, +u: S.Row()) -> Exp:
  match o:
    case O.gives{v}:
      unwound(x, v, u)
    case O.fails{c}:
      err(c)
    case O.undefined{}:
      unk()

def unwind_exp(+e: A.CypherExpr, +x: String, +db: R.CypherDatabase, +p: S.Row(), rows: Rows()) -> Exp:
  match rows:
    case Nil{}:
      ok(Nil{})
    case +u <> rest:
      join(unwind_of(F.meaning_here(e, db, u, p), x, u), unwind_exp(e, x, db, p, rest))

# --- Projections ---------------------------------------------------------------------------

type PExp is Data:
  pexp{rows: List<&2, Q.Projected>, errs: List<&2, String>, unknown: Bool}

def pjoin(a: PExp, b: PExp) -> PExp:
  match a b:
    case pexp{r1, e1, u1} pexp{r2, e2, u2}:
      pexp{List.append(&2, Q.Projected, r1, r2), List.append(&2, String, e1, e2), Bool.or(u1, u2)}

# the row of u's item values: Nothing if one fails (its category) or has no meaning
type Got is Data:
  got{row: S.Row()}
  bad{c: String}
  nomeaning{}

def got_more(o: O.Outcome, +name: String, rest: Got) -> Got:
  match o rest:
    case O.fails{c} _:
      bad{c}
    case _ bad{c}:
      bad{c}
    case O.undefined{} _:
      nomeaning{}
    case _ nomeaning{}:
      nomeaning{}
    case O.gives{v} got{r}:
      got{R.cypher_binding{name, v} <> r}

def item_row(items: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row()) -> Got:
  match items:
    case Nil{}:
      got{Nil{}}
    case A.cypher_return_item{+e, +alias, +text} <> rest:
      got_more(F.meaning_here(e, db, u, p), PRJ.projection_item_name(A.cypher_return_item{e, alias, text}), item_row(rest, db, p, u))

def built_of(g: Got, +u: S.Row()) -> PExp:
  match g:
    case got{r}:
      pexp{[Q.projected{r, u}], Nil{}, False{}}
    case bad{c}:
      pexp{Nil{}, [c], False{}}
    case nomeaning{}:
      pexp{Nil{}, Nil{}, True{}}

def built(+items: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), rows: Rows()) -> PExp:
  match rows:
    case Nil{}:
      pexp{Nil{}, Nil{}, False{}}
    case +u <> rest:
      pjoin(built_of(item_row(items, db, p, u), u), built(items, db, p, rest))

def distinct_go(+cols: List<&2, String>, xs: List<&2, Q.Projected>, +kept: List<&2, Q.Projected>) -> List<&2, Q.Projected>:
  match xs:
    case Nil{}:
      List.reverse(&2, Q.Projected, kept)
    case +x <> rest:
      distinct_go(cols, rest, Bool.pick(List<&2, Q.Projected>, Q.seen(cols, Q.row_of(x), kept), kept, x <> kept))

def distinct(d: Bool, +cols: List<&2, String>, xs: List<&2, Q.Projected>) -> List<&2, Q.Projected>:
  match d:
    case True{}:
      distinct_go(cols, xs, Nil{})
    case False{}:
      xs

# InOrder, as a Boolean
def cmp_then(m: Maybe<&2, Cmp>, then: Bool) -> Bool:
  match m:
    case Some{LT{}}:
      True{}
    case Some{EQ{}}:
      then
    case Some{GT{}}:
      False{}
    case None{}:
      True{}

def key_then(d: A.CypherSortOrder, ma: Maybe<&2, A.CypherValue>, mb: Maybe<&2, A.CypherValue>, then: Bool) -> Bool:
  match ma mb:
    case Some{a} Some{b}:
      cmp_then(Q.directed(d, Q.order_of(a, b)), then)
    case _ _:
      True{}

def in_order(order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), +ea: S.Row(), +eb: S.Row()) -> Bool:
  match order:
    case Nil{}:
      True{}
    case A.cypher_sort_item{+e, d} <> rest:
      key_then(d, F.value(e, db, ea, p), F.value(e, db, eb, p), in_order(rest, db, p, ea, eb))

def sorted_go(xs: List<&2, Q.Projected>, +order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), +x: Q.Projected) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case +y <> rest:
      Bool.and(in_order(order, db, p, Q.env_of(x), Q.env_of(y)), sorted_go(rest, order, db, p, y))

def sorted(+order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), xs: List<&2, Q.Projected>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case x <> rest:
      sorted_go(rest, order, db, p, x)

# a SKIP or LIMIT count: Some{Some{n}}, Some{None} without one, None if bad
type CountIs is Data:
  count_ok{n: Maybe<&2, Nat>}
  count_bad{c: String}
  count_unknown{}

def count_int(neg: Bool, w: W.W64) -> CountIs:
  match neg:
    case True{}:
      count_bad{"SyntaxError"}
    case False{}:
      count_ok{Some{Q.w64_nat(w)}}

def count_of(o: O.Outcome) -> CountIs:
  match o:
    case O.gives{A.cypher_integer{+w}}:
      count_int(W.i64_is_neg(w), w)
    case O.gives{A.cypher_float{_}}:
      count_bad{"SyntaxError"}
    case O.gives{_}:
      count_bad{"TypeError"}
    case O.fails{c}:
      count_bad{c}
    case O.undefined{}:
      count_unknown{}

def count(+db: R.CypherDatabase, +p: S.Row(), e: Maybe<&2, A.CypherExpr>) -> CountIs:
  match e:
    case None{}:
      count_ok{None{}}
    case Some{x}:
      count_of(F.meaning_here(x, db, Nil{}, p))

def keeps_by(+e: A.CypherExpr, +db: R.CypherDatabase, +p: S.Row(), xs: List<&2, Q.Projected>) -> Exp:
  match xs:
    case Nil{}:
      ok(Nil{})
    case +x <> rest:
      join(where_exp(Q.test(e, db, Q.env_of(x), p), Q.row_of(x)), keeps_by(e, db, p, rest))

def keeps(w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), xs: List<&2, Q.Projected>) -> Exp:
  match w:
    case None{}:
      ok(Q.rows_only(xs))
    case Some{e}:
      keeps_by(e, db, p, xs)

def length(xs: List<&2, Q.Projected>) -> Nat:
  List.length(&2, Q.Projected, xs)

def nat_min(a: Nat, b: Nat) -> Nat:
  match a b:
    case 0n _:
      0n
    case _ 0n:
      0n
    case 1n+x 1n+y:
      1n+nat_min(x, y)

def nat_sub(a: Nat, b: Nat) -> Nat:
  match a b:
    case _ 0n:
      a
    case 0n _:
      0n
    case 1n+x 1n+y:
      nat_sub(x, y)

def nat_eq(a: Nat, b: Nat) -> Bool:
  match a b:
    case 0n 0n:
      True{}
    case 1n+x 1n+y:
      nat_eq(x, y)
    case _ _:
      False{}

def paged_len(sk: Maybe<&2, Nat>, li: Maybe<&2, Nat>, n: Nat) -> Nat:
  match sk li:
    case None{} None{}:
      n
    case Some{s} None{}:
      nat_sub(n, s)
    case None{} Some{l}:
      nat_min(n, l)
    case Some{s} Some{l}:
      nat_min(nat_sub(n, s), l)

def is_nil(-T: Data, xs: List<&2, T>) -> Bool:
  match xs:
    case Nil{}:
      True{}
    case _:
      False{}

# the evaluator's projected rows, with the rows they are of
def pairs(rows: List<&2, PRJ.CypherProjectedRow>) -> List<&2, Q.Projected>:
  match rows:
    case Nil{}:
      Nil{}
    case PRJ.cypher_projected_row{env, [u], _} <> rest:
      Q.projected{env, u} <> pairs(rest)
    case PRJ.cypher_projected_row{env, _, _} <> rest:
      Q.projected{env, Nil{}} <> pairs(rest)

def has_paging(skip: Maybe<&2, A.CypherExpr>, limit: Maybe<&2, A.CypherExpr>) -> Bool:
  match skip limit:
    case None{} None{}:
      False{}
    case _ _:
      True{}

def judge_all(e: Exp, in_order: Bool, rows: Rows()) -> U32:
  match e:
    case exp{_, _, True{}}:
      1
    case exp{want, Nil{}, False{}}:
      Bool.pick(U32, Bool.and(in_order, bag_eq(rows, want)), 0, 2)
    case exp{_, _, False{}}:
      2

# with SKIP or LIMIT: in order, a sub-bag of what the WHERE keeps, and as many
# as paging leaves where there is no WHERE (a partial check)
def judge_paged(e: Exp, in_order: Bool, no_where: Bool, len_ok: Bool, rows: Rows()) -> U32:
  match e:
    case exp{_, _, True{}}:
      1
    case exp{want, _, False{}}:
      Bool.pick(U32, Bool.and(Bool.and(in_order, sub_bag(rows, want)), Bool.or(Bool.not(no_where), len_ok)), 0, 2)

def opt_list(m: Maybe<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match m:
    case None{}:
      Nil{}
    case Some{x}:
      [x]

# the rows got, against the rows built (b, after DISTINCT), with the counts
def judge_rows(
  +order: List<&2, A.CypherSortItem>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  paging: Bool,
  sk: Maybe<&2, Nat>,
  li: Maybe<&2, Nat>,
  +db: R.CypherDatabase,
  +p: S.Row(),
  +b: List<&2, Q.Projected>,
  +g: List<&2, Q.Projected>
) -> U32:
  match paging:
    case False{}:
      judge_all(keeps(where_expr, db, p, b), sorted(order, db, p, g), Q.rows_only(g))
    case True{}:
      judge_paged(keeps(where_expr, db, p, b), sorted(order, db, p, g), is_nil(A.CypherExpr, opt_list(where_expr)), nat_eq(length(g), paged_len(sk, li, length(b))), Q.rows_only(g))

def judge_proj.counts(
  +order: List<&2, A.CypherSortItem>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +paging: Bool,
  sk: CountIs,
  li: CountIs,
  +db: R.CypherDatabase,
  +p: S.Row(),
  +b: List<&2, Q.Projected>,
  got: R.CypherEval<List<&2, Q.Projected>>
) -> U32:
  match sk li got:
    case count_unknown{} _ _:
      1
    case _ count_unknown{} _:
      1
    case count_bad{c} _ R.eval_error{x}:
      Bool.pick(U32, String.eq(c, R.error_category(x)), 0, 2)
    case _ count_bad{c} R.eval_error{x}:
      Bool.pick(U32, String.eq(c, R.error_category(x)), 0, 2)
    case count_ok{s} count_ok{l} R.eval_ok{g}:
      judge_rows(order, where_expr, paging, s, l, db, p, b, g)
    case _ _ _:
      2

def judge_proj.b(
  bt: PExp,
  +distinct_: Bool,
  +items: List<&2, A.CypherReturnItem>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +order: List<&2, A.CypherSortItem>,
  +skip: Maybe<&2, A.CypherExpr>,
  +limit: Maybe<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +p: S.Row(),
  got: R.CypherEval<List<&2, Q.Projected>>
) -> U32:
  match bt got:
    case pexp{_, _, True{}} _:
      1
    case pexp{_, _ <> _, False{}} R.eval_ok{_}:
      2
    case pexp{_, cs, False{}} R.eval_error{+x}:
      Bool.pick(U32, has(R.error_category(x), cs), 0, judge_proj.counts(order, where_expr, has_paging(skip, limit), count(db, p, skip), count(db, p, limit), db, p, Nil{}, R.eval_error{x}))
    case pexp{b, Nil{}, False{}} _:
      judge_proj.counts(order, where_expr, has_paging(skip, limit), count(db, p, skip), count(db, p, limit), db, p, distinct(distinct_, PRJ.projection_columns(items), b), got)

# a projection without aggregation: got is the evaluator's answer
def judge_proj(
  +distinct_: Bool,
  +items: List<&2, A.CypherReturnItem>,
  +where_expr: Maybe<&2, A.CypherExpr>,
  +order: List<&2, A.CypherSortItem>,
  +skip: Maybe<&2, A.CypherExpr>,
  +limit: Maybe<&2, A.CypherExpr>,
  +db: R.CypherDatabase,
  +p: S.Row(),
  +rows: Rows(),
  got: R.CypherEval<List<&2, Q.Projected>>
) -> U32:
  judge_proj.b(built(items, db, p, rows), distinct_, items, where_expr, order, skip, limit, db, p, got)

def star_items(names: List<&2, String>) -> List<&2, A.CypherReturnItem>:
  Q.star_items(names)

def expand(+items: List<&2, A.CypherReturnItem>, +scope: List<&2, String>) -> List<&2, A.CypherReturnItem>:
  Bool.pick(List<&2, A.CypherReturnItem>, PRJ.projection_has_star(items), List.append(&2, A.CypherReturnItem, Q.star_items(scope), Q.no_star(items)), items)

def aggregates(+items: List<&2, A.CypherReturnItem>, +order: List<&2, A.CypherSortItem>) -> Bool:
  Bool.or(PRJ.projection_items_have_aggregate(items), PRJ.projection_order_has_aggregate(order))

def result_pairs(r: R.CypherEval<PRJ.CypherProjectionResult>) -> R.CypherEval<List<&2, Q.Projected>>:
  match r:
    case R.eval_error{x}:
      R.eval_error{x}
    case R.eval_ok{PRJ.cypher_projection_result{_, rows}}:
      R.eval_ok{pairs(rows)}

def result_cols(r: R.CypherEval<PRJ.CypherProjectionResult>) -> Maybe<&2, List<&2, String>>:
  match r:
    case R.eval_ok{PRJ.cypher_projection_result{cols, _}}:
      Some{cols}
    case _:
      None{}

def strings_eq(xs: List<&2, String>, ys: List<&2, String>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case x <> xr y <> yr:
      Bool.and(String.eq(x, y), strings_eq(xr, yr))
    case _ _:
      False{}

def same_set(+xs: List<&2, String>, +ys: List<&2, String>) -> Bool:
  Bool.and(S.labels_in(xs, ys), S.labels_in(ys, xs))

def cols_ok.go(star: Bool, +want: List<&2, String>, +cols: List<&2, String>) -> Bool:
  match star:
    case True{}:
      Bool.and(same_set(want, cols), nat_eq(List.length(&2, String, want), List.length(&2, String, cols)))
    case False{}:
      strings_eq(want, cols)

# columns: the items' names; for `*`, in any order
def cols_ok(star: Bool, +want: List<&2, String>, got: Maybe<&2, List<&2, String>>) -> Bool:
  match got:
    case None{}:
      True{}
    case Some{cols}:
      cols_ok.go(star, want, cols)

def cols_verdict(cols_right: Bool, +v: U32) -> U32:
  Bool.pick(U32, Bool.or(U32.is_eq(v, 1), cols_right), v, 2)

# a projection, run by the evaluator (scope: the RETURN's, or Nil for WITH as
# the evaluator has it), judged against the scope's expansion of `*`
def check_proj(pr: A.CypherProjection, +scope: List<&2, String>, +eval_scope: List<&2, String>, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows()) -> U32:
  match pr:
    case A.cypher_projection{+d, +items, +w, +order, +skip, +limit}:
      +items2 = expand(items, scope)
      +r = PRJ.evaluate_projection_with_scope_hook(~QE.subquery_hook_5, A.cypher_projection{d, items, w, order, skip, limit}, rows, db, p, eval_scope)
      Bool.pick(U32, aggregates(items2, order), 1,
        cols_verdict(cols_ok(PRJ.projection_has_star(items), PRJ.projection_columns(items2), result_cols(r)), judge_proj(d, items2, w, order, skip, limit, db, p, rows, result_pairs(r))))

# --- Clause by clause ----------------------------------------------------------------------

def clause_rows(r: R.CypherEval<QE.CypherClausesOut>) -> R.CypherEval<Rows()>:
  match r:
    case R.eval_error{x}:
      R.eval_error{x}
    case R.eval_ok{QE.clauses_out{QE.cypher_query_state{_, rows}, _}}:
      R.eval_ok{rows}

def run_clause(+c: A.CypherQueryClause, +db: R.CypherDatabase, +rows: Rows(), +p: S.Row()) -> R.CypherEval<QE.CypherClausesOut>:
  QE.eval_query_clauses_go(~QE.subquery_hook_5, [c], QE.cypher_query_state{db, rows}, R.database_fresh_id(db), p, Nil{})

def check_clause(c: A.CypherQueryClause, +scope: List<&2, String>, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows(), +got: R.CypherEval<Rows()>) -> U32:
  match c:
    case A.clause_reading{A.clause_match{optional, pattern, w}}:
      judge(match_exp(pattern, w, optional, False{}, db, p, rows), got)
    case A.clause_reading{A.clause_mandatory_match{pattern, w}}:
      judge(match_exp(pattern, w, False{}, True{}, db, p, rows), got)
    case A.clause_reading{A.clause_unwind{e, x}}:
      judge(unwind_exp(e, x, db, p, rows), got)
    case A.clause_reading{A.clause_with{pr}}:
      check_proj(pr, scope, Nil{}, db, p, rows)
    case _:
      1

def next_rows(r: R.CypherEval<QE.CypherClausesOut>) -> Maybe<&2, Rows()>:
  match r:
    case R.eval_ok{QE.clauses_out{QE.cypher_query_state{_, rows}, _}}:
      Some{rows}
    case _:
      None{}

def clause_name(c: A.CypherQueryClause) -> String:
  match c:
    case A.clause_reading{A.clause_match{_, _, _}}:
      "MATCH"
    case A.clause_reading{A.clause_mandatory_match{_, _}}:
      "MANDATORY MATCH"
    case A.clause_reading{A.clause_unwind{_, _}}:
      "UNWIND"
    case A.clause_reading{A.clause_with{_}}:
      "WITH"
    case _:
      "other"

# --- UNION ------------------------------------------------------------------------------------

def finish(pr: Maybe<&2, A.CypherProjection>, +all: List<&2, A.CypherQueryClause>, +db: R.CypherDatabase, +p: S.Row(), +rs: Rows(), +text: String, t: Tally) -> Tally:
  match pr:
    case None{}:
      t
    case Some{x}:
      note(t, check_proj(x, QE.query_scope_names(all), QE.query_scope_names(all), db, p, rs), text ++ " [RETURN]")

def clauses_go(cs: List<&2, A.CypherQueryClause>, +all: List<&2, A.CypherQueryClause>, pr: Maybe<&2, A.CypherProjection>, +scope: List<&2, String>, +db: R.CypherDatabase, +p: S.Row(), rows: Maybe<&2, Rows()>, +text: String, t: Tally) -> Tally:
  match cs rows:
    case _ None{}:
      t
    case Nil{} Some{+rs}:
      finish(pr, all, db, p, rs, text, t)
    case +c <> rest Some{+rs}:
      +r = run_clause(c, db, rs, p)
      clauses_go(rest, all, pr, Q.scope_after(c, scope), db, p, next_rows(r), text, note(t, check_clause(c, scope, db, p, rs, clause_rows(r)), text ++ " [" ++ clause_name(c) ++ "]"))

def as_row(cols: List<&2, String>, vs: List<&2, A.CypherValue>) -> S.Row():
  match cols vs:
    case c <> cs v <> more:
      R.cypher_binding{c, v} <> as_row(cs, more)
    case _ _:
      Nil{}

def as_rows(+cols: List<&2, String>, vss: List<&2, List<&2, A.CypherValue>>) -> Rows():
  match vss:
    case Nil{}:
      Nil{}
    case vs <> rest:
      as_row(cols, vs) <> as_rows(cols, rest)

def align(cols: List<&2, String>, +bcols: List<&2, String>, +vs: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match cols:
    case Nil{}:
      Nil{}
    case +c <> rest:
      B.or_else(A.CypherValue, Q.col_value(c, bcols, vs), A.cypher_null{}) <> align(rest, bcols, vs)

def align_all(+cols: List<&2, String>, +bcols: List<&2, String>, vss: List<&2, List<&2, A.CypherValue>>) -> List<&2, List<&2, A.CypherValue>>:
  match vss:
    case Nil{}:
      Nil{}
    case vs <> rest:
      align(cols, bcols, vs) <> align_all(cols, bcols, rest)

def dedup(xs: List<&2, List<&2, A.CypherValue>>, +kept: List<&2, List<&2, A.CypherValue>>) -> List<&2, List<&2, A.CypherValue>>:
  match xs:
    case Nil{}:
      List.reverse(&2, List<&2, A.CypherValue>, kept)
    case +x <> rest:
      dedup(rest, Bool.pick(List<&2, List<&2, A.CypherValue>>, Q.values_seen(x, kept), kept, x <> kept))

type UExp is Data:
  uexp{cols: Maybe<&2, List<&2, String>>, rows: List<&2, List<&2, A.CypherValue>>, errs: List<&2, String>}

def branch_add(u: UExp, r: R.CypherEval<QE.CypherQueryResult>) -> UExp:
  match u r:
    case uexp{cols, rows, errs} R.eval_error{x}:
      uexp{cols, rows, List.append(&2, String, errs, [R.error_category(x)])}
    case uexp{+cols, rows, errs} R.eval_ok{QE.cypher_query_result{_, +bcols, brows}}:
      uexp{Some{Q.first_cols(cols, bcols)}, List.append(&2, List<&2, A.CypherValue>, rows, align_all(Q.first_cols(cols, bcols), bcols, Q.values_of(brows))), errs}

def union_exp(bs: List<&2, A.CypherQuery>, +db: R.CypherDatabase, u: UExp) -> UExp:
  match bs:
    case Nil{}:
      u
    case b <> rest:
      union_exp(rest, db, branch_add(u, QE.eval_single_query(b, db, Nil{}, Nil{})))

def judge_union.ok(all: Bool, cols: Maybe<&2, List<&2, String>>, +rows: List<&2, List<&2, A.CypherValue>>, cs: List<&2, String>, gcols: List<&2, String>, grows: List<&2, PRJ.CypherProjectedRow>) -> U32:
  match cols cs:
    case Some{+c} Nil{}:
      Bool.pick(U32, Bool.and(strings_eq(c, gcols), bag_eq(as_rows(c, Q.values_of(grows)), as_rows(c, Bool.pick(List<&2, List<&2, A.CypherValue>>, all, rows, dedup(rows, Nil{}))))), 0, 2)
    case _ _:
      2

def judge_union.got(all: Bool, cols: Maybe<&2, List<&2, String>>, rows: List<&2, List<&2, A.CypherValue>>, cs: List<&2, String>, got: R.CypherEval<QE.CypherQueryResult>) -> U32:
  match got:
    case R.eval_error{x}:
      Bool.pick(U32, has(R.error_category(x), cs), 0, 2)
    case R.eval_ok{QE.cypher_query_result{_, gcols, grows}}:
      judge_union.ok(all, cols, rows, cs, gcols, grows)

def judge_union(all: Bool, u: UExp, got: R.CypherEval<QE.CypherQueryResult>) -> U32:
  match u:
    case uexp{cols, rows, cs}:
      judge_union.got(all, cols, rows, cs, got)

def branches_go(bs: List<&2, A.CypherQuery>, +db: R.CypherDatabase, +text: String, t: Tally) -> Tally:
  match bs:
    case Nil{}:
      t
    case A.query_single{+cs, pr} <> rest:
      branches_go(rest, db, text, clauses_go(cs, cs, pr, Nil{}, db, Nil{}, Some{[Nil{}]}, text, t))
    case _ <> rest:
      branches_go(rest, db, text, t)

# --- The whole run against the clauses run one at a time (no row cap) -----------------------

def out_state(r: R.CypherEval<QE.CypherClausesOut>) -> R.CypherEval<QE.CypherQueryState>:
  match r:
    case R.eval_error{e}:
      R.eval_error{e}
    case R.eval_ok{QE.clauses_out{st, _}}:
      R.eval_ok{st}

def steps_run(cs: List<&2, A.CypherQueryClause>, +p: S.Row(), r: R.CypherEval<QE.CypherQueryState>) -> R.CypherEval<QE.CypherQueryState>:
  match cs r:
    case _ R.eval_error{e}:
      R.eval_error{e}
    case Nil{} R.eval_ok{st}:
      R.eval_ok{st}
    case c <> rest R.eval_ok{QE.cypher_query_state{+db, +rows}}:
      steps_run(rest, p, out_state(run_clause(c, db, rows, p)))

def steps_answer(+cs: List<&2, A.CypherQueryClause>, +pr: Maybe<&2, A.CypherProjection>, r: R.CypherEval<QE.CypherQueryState>) -> R.CypherEval<QE.CypherQueryResult>:
  match r:
    case R.eval_error{e}:
      R.eval_error{e}
    case R.eval_ok{st}:
      QE.finish_query_projection(~QE.subquery_hook_5, QE.query_projection(pr, cs, Nil{}), st, Nil{}, QE.query_scope_names(cs))

def same_answer(a: R.CypherEval<QE.CypherQueryResult>, b: R.CypherEval<QE.CypherQueryResult>) -> U32:
  match a b:
    case R.eval_error{x} R.eval_error{y}:
      Bool.pick(U32, String.eq(R.error_category(x), R.error_category(y)), 0, 2)
    case R.eval_ok{QE.cypher_query_result{_, +c1, r1}} R.eval_ok{QE.cypher_query_result{_, c2, r2}}:
      Bool.pick(U32, Bool.and(strings_eq(c1, c2), bag_eq(as_rows(c1, Q.values_of(r1)), as_rows(c1, Q.values_of(r2)))), 0, 2)
    case _ _:
      2

def on_query(q: A.CypherQuery, +db: R.CypherDatabase, +text: String, t: Tally) -> Tally:
  match q:
    case A.query_single{+cs, +pr}:
      note(clauses_go(cs, cs, pr, Nil{}, db, Nil{}, Some{[Nil{}]}, text, t), same_answer(QE.eval_query(A.query_single{cs, pr}, db, Nil{}, Nil{}), steps_answer(cs, pr, steps_run(cs, Nil{}, R.eval_ok{QE.cypher_query_state{db, [Nil{}]}}))), text ++ " [whole run]")
    case A.query_union{+bs, +all}:
      note(branches_go(bs, db, text, t), judge_union(all, union_exp(bs, db, uexp{None{}, Nil{}, Nil{}}), QE.eval_query(A.query_union{bs, all}, db, Nil{}, Nil{})), text ++ " [UNION]")

def on_parse(r: P.CypherParse<A.CypherQuery>, +db: R.CypherDatabase, +text: String, t: Tally) -> Tally:
  match r:
    case P.parse_ok{q, _}:
      on_query(q, db, text, t)
    case P.parse_error{_, _}:
      note(t, 2, "PARSE " ++ text)

# --- The graphs (SpecMatchTest's) ------------------------------------------------------------

def node(id: String, labels: List<&2, String>, x: A.CypherValue) -> A.CypherNodeValue:
  A.cypher_node_value{id, labels, [A.cypher_map_entry{"x", x}]}

def node_a() -> A.CypherNodeValue:
  node("a", ["P"], A.int(1))

def node_b() -> A.CypherNodeValue:
  node("b", ["P", "Q"], A.cypher_null{})

def node_c() -> A.CypherNodeValue:
  node("c", ["Q"], A.int(2))

def ends(+k: U32) -> String & String:
  Bool.pick(
    String & String,
    U32.is_lt(k, 2),
    ("a", Bool.pick(String, U32.is_eq(k, 0), "a", "b")),
    ("b", Bool.pick(String, U32.is_eq(k, 2), "a", "c"))
  )

def rel.go(+i: U32, e: String & String) -> A.CypherRelationshipValue:
  match e:
    case (from, to):
      A.cypher_relationship_value{"r" ++ U32.show(i), Bool.pick(String, U32.is_eq(i, 1), "S", "R"), from, to, [A.cypher_map_entry{"w", A.int(i)}]}

def graph_rels(n: Nat, +i: U32, +k: U32) -> List<&2, A.CypherRelationshipValue>:
  match n:
    case 0n:
      Nil{}
    case 1n+m:
      List.append(&2, A.CypherRelationshipValue, Bool.pick(List<&2, A.CypherRelationshipValue>, U32.is_eq((k % 5 : U32), 4), Nil{}, [rel.go(i, ends((k % 5 : U32)))]), graph_rels(m, (i + 1 : U32), (k / 5 : U32)))

def graph(+k: U32) -> R.CypherDatabase:
  R.cypher_database{[node_a(), node_b(), node_c()], graph_rels(2n, 1, k)}

def queries() -> List<&2, String>:
  [
    "MATCH (n) RETURN n", "MATCH (n) WHERE n.x = 1 RETURN n", "MATCH (n:P) WHERE n.x IS NULL RETURN n", "MATCH (n) WHERE n.x RETURN n",
    "OPTIONAL MATCH (n:Z) RETURN n", "MATCH (n) OPTIONAL MATCH (n)-[r]->(m) RETURN n, r, m", "MATCH (n) OPTIONAL MATCH (n)-->(m) WHERE m.x = 1 RETURN n, m",
    "MANDATORY MATCH (n:Q) RETURN n", "MATCH (n) MANDATORY MATCH (n)-->(m) RETURN m", "MATCH (n)-[r]->(m) WHERE r.w > 1 RETURN r", "MATCH (n), (m) WHERE n.x < m.x RETURN n, m",
    "MATCH p = shortestPath((n)-[*]->(m)) RETURN p", "MATCH p = allShortestPaths((n)-[*]-(m)) WHERE n <> m RETURN p", "MATCH (n) MATCH (n)-[r]-(m) RETURN r",
    "MATCH (n)-[r*]->(m) WHERE size(r) > 1 RETURN n, m", "MATCH (n) WHERE n.x / 0 = 1 RETURN n",
    "UNWIND [1, 2, null] AS x RETURN x", "UNWIND null AS x RETURN x", "UNWIND 5 AS x RETURN x", "MATCH (n) UNWIND [n.x, 2] AS y RETURN n, y",
    "UNWIND [1, 1 / 0] AS x RETURN x", "UNWIND [[1, 2], [3]] AS x UNWIND x AS y RETURN y", "UNWIND [] AS x RETURN x",
    "UNWIND [3, 1, 2] AS x RETURN x ORDER BY x", "UNWIND [3, 1, 2] AS x RETURN x ORDER BY x DESC", "UNWIND [3, 1, 2, 1] AS x RETURN DISTINCT x",
    "UNWIND [3, 1, 2] AS x RETURN x ORDER BY x SKIP 1 LIMIT 1", "UNWIND [1, 2, 3] AS x WITH x WHERE x > 1 RETURN x",
    "UNWIND [1, 2, 3] AS x WITH x ORDER BY x LIMIT 2 WHERE x > 1 RETURN x", "UNWIND [1, 2, 3] AS x WITH x ORDER BY x DESC SKIP 1 WHERE x > 1 RETURN x",
    "MATCH (n) RETURN *", "MATCH (n)-[r]->(m) RETURN *", "MATCH (n) RETURN *, n.x AS y", "MATCH (n:Z) RETURN *", "MATCH (n) WITH * RETURN n",
    "UNWIND [1, 'a', null, 2.5, [1], true, [], {k: 1}, -1] AS x RETURN x ORDER BY x", "UNWIND [1, 'a', null, 2.5, [1, null], true, [1]] AS x RETURN x ORDER BY x DESC",
    "UNWIND [0.0 / 0.0, 1.0, -1, 1] AS x RETURN x ORDER BY x", "UNWIND [1, 1.0, null, null, [null], [null], 0.0 / 0.0, 0.0 / 0.0] AS x RETURN DISTINCT x",
    "UNWIND [1, 2] AS x RETURN x LIMIT -1", "UNWIND [1, 2] AS x RETURN x SKIP 1.5", "UNWIND [1, 2] AS x RETURN x LIMIT 'a'", "UNWIND [1, 2] AS x RETURN x LIMIT 0",
    "MATCH (n) WITH n.x AS x ORDER BY x RETURN x", "MATCH (n) WITH n ORDER BY n.x DESC RETURN n", "MATCH (n) RETURN n.x AS x ORDER BY n.x",
    "MATCH (n) WITH n, n.x AS x WHERE x > 0 RETURN n", "MATCH (n) WITH DISTINCT n.x AS x RETURN x", "MATCH (n)-[r]-(m) RETURN DISTINCT n, m",
    "MATCH (n) RETURN n.x + 1 AS y, n", "MATCH (n) RETURN n.x, n.x * 2", "MATCH (n) WITH n AS m MATCH (m)-->(o) RETURN o",
    "RETURN 1 AS a UNION RETURN 1 AS a", "RETURN 1 AS a UNION ALL RETURN 1 AS a", "RETURN 1 AS a, 2 AS b UNION RETURN 2 AS b, 1 AS a",
    "MATCH (n) RETURN n.x AS x UNION MATCH (m) RETURN m.x AS x", "MATCH (n) RETURN n.x AS x UNION ALL UNWIND [1, 2] AS x RETURN x",
    "UNWIND [1, 2] AS x RETURN x UNION RETURN 1 / 0 AS x", "RETURN null AS a UNION RETURN null AS a", "UNWIND [[1, null], [1, null]] AS a RETURN a UNION RETURN 2 AS a",
    "UNWIND range(1, 10) AS x WITH x LIMIT 3 RETURN x", "UNWIND [1, 2, 3, 4] AS x WITH x SKIP 1 LIMIT 2 WHERE x > 2 RETURN x", "MATCH (n) UNWIND [[(n)-->(m) | m.x], exists((n)-->())] AS x WITH x LIMIT 1 RETURN x",
    "UNWIND range(1, 3) AS x WITH x LIMIT 0 RETURN x", "UNWIND range(1, 10, 0) AS x WITH x LIMIT 1 RETURN x", "MATCH (n) UNWIND range(1, n.x) AS x WITH x LIMIT 2 RETURN x",
    "UNWIND [1, 2, 3] AS x WITH x AS y LIMIT 2 RETURN y", "MATCH (n) UNWIND [n, 1 / n.x] AS x WITH x LIMIT 1 RETURN x"
  ]

def on_graphs(n: Nat, +k: U32, +text: String, t: Tally) -> Tally:
  match n:
    case 0n:
      t
    case 1n+m:
      on_graphs(m, (k + 1 : U32), text, on_parse(QP.parse_query_text(text), graph(k), text ++ " on graph " ++ U32.show(k), t))

def on_queries(texts: List<&2, String>, t: Tally) -> Tally:
  match texts:
    case Nil{}:
      t
    case +text <> rest:
      on_queries(rest, on_graphs(25n, 0, text, t))

def main() -> Tally:
  on_queries(queries(), tally{0, 0, 0, Nil{}})
