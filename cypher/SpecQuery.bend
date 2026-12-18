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
import ./ExprEval.bend as E
import ./Spec.bend as S
import ./ProcedureEval.bend as PR
import ./QueryEval.bend as QE
import ./Semantic.bend as SEM
import ./ProjectionEval.bend as PRJ
import ./PatternEval.bend as PE
import ./SpecTests.bend as ST
import ./PatternExprEval.bend as PX
import ./Float64.bend as FL
import ./FormalEq.bend as FQ
import ./FormalOrder.bend as FO
import ./Word64.bend as W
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

# --- Bags ----------------------------------------------------------------------------
# Rows are a bag: their order is free unless ORDER BY fixes it (Francis et al.
# 6.2: tables are bags; openCypher 9, "ORDER BY": "the order of rows is not
# guaranteed" without it). ys holds the elements of xs, each as often, in some
# order: x is taken from its place in ys, and the rest of xs is the rest of ys.

def Rows() -> Data:
  List<&2, S.Row()>

type Perm<-T: Data, -xs: List<&2, T>, -ys: List<&2, T>> is Type:
  perm_nil{hx: {xs == [] : List<&2, T>}, hy: {ys == [] : List<&2, T>}}
  perm_cons{x: T, rest: List<&2, T>, hx: {xs == x <> rest : List<&2, T>}, l: List<&2, T>, r: List<&2, T>, hy: {ys == List.append(&2, T, l, x <> r) : List<&2, T>}, k: Perm<T, rest, List.append(&2, T, l, r)>}

# --- What an expression says --------------------------------------------------------
# Expressions mean what Formal.bend says, patterns answered by the matcher
# (Spec.bend's matches, SpecLaws.match_right). What a subquery (EXISTS { },
# COUNT { }) yields is still the evaluator's own answer (QE.subquery_hook_5):
# the clauses' meaning of a subquery is not written here yet, as Formal.bend
# still takes some functions from the evaluator. Where an expression has no
# meaning (undefined), every answer is right; where it fails, the query stops
# with that category.

def said(e: A.CypherExpr, db: R.CypherDatabase, u: S.Row(), p: S.Row()) -> O.Outcome:
  F.meaning(~(+d => +q => a => +r => PX.ask_rows(d, q, a, r, s => QE.subquery_hook_5(d, q, s, r))), e, db, u, p)

# the value, where it has one
def value_here(e: A.CypherExpr, db: R.CypherDatabase, u: S.Row(), p: S.Row()) -> Maybe<&2, A.CypherValue>:
  O.value_of(said(e, db, u, p))

# a condition's truth value: true, false or null; any other value is a
# TypeError (Formal.a_truth; openCypher 9, "WHERE": a predicate)
def test(e: A.CypherExpr, db: R.CypherDatabase, r: S.Row(), p: S.Row()) -> O.Outcome:
  O.on(said(e, db, r, p), F.a_truth)

# true, or no meaning
def TrueOr(o: O.Outcome) -> Type:
  match o:
    case O.gives{A.cypher_bool{True{}}}:
      Unit
    case O.undefined{}:
      Unit
    case _:
      Empty

# false or null, or no meaning: WHERE drops the row ("null is not true")
def FalseOr(o: O.Outcome) -> Type:
  match o:
    case O.gives{A.cypher_bool{False{}}}:
      Unit
    case O.gives{A.cypher_null{}}:
      Unit
    case O.undefined{}:
      Unit
    case _:
      Empty

# the expression fails with the category c (or has no meaning)
def Fails(o: O.Outcome, +c: String) -> Type:
  match o:
    case O.fails{k}:
      {k == c : String}
    case O.gives{_}:
      Empty
    case O.undefined{}:
      Unit

# the value the name has is the expression's (any, where it has no meaning)
def ValueIs(o: O.Outcome, m: Maybe<&2, A.CypherValue>) -> Type:
  match o:
    case O.gives{v}:
      {m == Some{v} : Maybe<&2, A.CypherValue>}
    case O.fails{_}:
      Empty
    case O.undefined{}:
      Unit

def KeptBy(w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), +r: S.Row()) -> Type:
  match w:
    case None{}:
      Unit
    case Some{e}:
      TrueOr(test(e, db, r, p))

def DroppedBy(w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), +r: S.Row()) -> Type:
  match w:
    case None{}:
      Empty
    case Some{e}:
      FalseOr(test(e, db, r, p))

def WhereFails(w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +c: String) -> Type:
  match w:
    case None{}:
      Empty
    case Some{e}:
      Fails(test(e, db, r, p), c)

# kept is rows, in order, less those the WHERE drops
def Filter(+w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), rows: Rows(), kept: Rows()) -> Type:
  match rows kept:
    case Nil{} Nil{}:
      Unit
    case Nil{} _ <> _:
      Empty
    case +r <> rest Nil{}:
      DroppedBy(w, db, p, r) & Filter(w, db, p, rest, Nil{})
    case +r <> rest +k <> +more:
      Either<&1, &1, {r == k : S.Row()} & KeptBy(w, db, p, r) & Filter(w, db, p, rest, more), DroppedBy(w, db, p, r) & Filter(w, db, p, rest, k <> more)>

# --- MATCH ---------------------------------------------------------------------------
# MATCH, OPTIONAL MATCH and MANDATORY MATCH with their WHERE: each incoming row
# u gives the rows of its matches (Spec.Matches) the WHERE keeps (openCypher 9,
# "MATCH" and "WHERE"; Francis et al. 6.2: [[MATCH pi WHERE e]](T) is the union
# over u in T of {u . u' | u' in match(pi, G, u), [[e]] = true}).
# shortestPath and allShortestPaths parts keep their shortest rows among those
# (Spec.KeepsAll), the clause naming every path and relationship of the pattern
# first (PE.with_hidden_names, a renaming) and forgetting those names after.

def parts_of(pattern: A.CypherPattern) -> List<&2, A.CypherPatternPart>:
  match pattern:
    case A.cypher_pattern{parts}:
      parts

def shortest_of(specs: List<&2, PE.CypherShortestSpec>) -> List<&2, S.ShortestPart>:
  match specs:
    case Nil{}:
      Nil{}
    case PE.shortest_spec{name, all, others} <> rest:
      S.shortest_part{name, all, others} <> shortest_of(rest)

def named_parts(+pattern: A.CypherPattern) -> List<&2, A.CypherPatternPart>:
  parts_of(PE.with_hidden_names(pattern))

# the rows u's matches give that the WHERE keeps
def Kept(+pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), kept: Rows()) -> Type:
  Sigma<&1, &1, Rows(), +ms => S.Matches<named_parts(pattern), db, p, u, ms> & Sigma<&1, &1, Rows(), +f => Filter(where_expr, db, p, ms, f) & Sigma<&1, &1, Rows(), +s => S.KeepsAll(shortest_of(PE.shortest_specs(named_parts(pattern), Nil{})), f, s) & {kept == PE.drop_hidden_names(PE.with_hidden_names(pattern), s) : Rows()}>>>

# the names the pattern binds that u does not are null in r, r keeps u
# (OPTIONAL MATCH: "null will be used for missing parts", openCypher 9)
def NullsFor(names: List<&2, String>, +u: S.Row(), +r: S.Row()) -> Type:
  match names:
    case Nil{}:
      Unit
    case +a <> rest:
      Either<&1, &1, {S.has_label(a, S.dom(u)) == True{} : Bool}, {F.record_get(a, r) == Some{A.cypher_null{}} : Maybe<&2, A.CypherValue>}> & NullsFor(rest, u, r)

def NullRow(+names: List<&2, String>, +u: S.Row(), +r: S.Row()) -> Type:
  S.Same(S.dom(u), u, r) & NullsFor(names, u, r) & {S.labels_in(S.dom(r), List.append(&2, String, S.dom(u), names)) == True{} : Bool}

def OptRow(+pattern: A.CypherPattern, +u: S.Row(), kept: Rows(), out: Rows()) -> Type:
  match kept:
    case Nil{}:
      Sigma<&1, &1, S.Row(), +r => {out == [r] : Rows()} & NullRow(S.parts_free(parts_of(pattern)), u, r)>
    case k <> more:
      {out == k <> more : Rows()}

def Optional(optional: Bool, +pattern: A.CypherPattern, +u: S.Row(), kept: Rows(), out: Rows()) -> Type:
  match optional:
    case False{}:
      {out == kept : Rows()}
    case True{}:
      OptRow(pattern, u, kept, out)

def NonEmpty(kept: Rows()) -> Type:
  match kept:
    case Nil{}:
      Empty
    case _ <> _:
      Unit

# MANDATORY MATCH: every row has a match
def Mandatory(mandatory: Bool, kept: Rows()) -> Type:
  match mandatory:
    case False{}:
      Unit
    case True{}:
      NonEmpty(kept)

def MatchRow(+pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>, +optional: Bool, +mandatory: Bool, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +out: Rows()) -> Type:
  Sigma<&1, &1, Rows(), +kept => Kept(pattern, where_expr, db, p, u, kept) & Mandatory(mandatory, kept) & Optional(optional, pattern, u, kept, out)>

# The pattern the matcher runs (its conditions that hold a pattern lifted into
# the WHERE, PatternEval.lift_conditions), and whether every test it finds
# true on a match it gives has a meaning (SpecTests.decided, the hypothesis of
# SpecLaws.match_right). Where one has none (two points compared, rand(), ...),
# no source says whether the row passes it: as for any expression without a
# meaning, every answer for that incoming row is right.
def matched_parts(+pattern: A.CypherPattern) -> List<&2, A.CypherPatternPart>:
  parts_of(PE.lifted_pattern(PE.lift_conditions(PE.with_hidden_names(pattern))))

def Undecided(+pattern: A.CypherPattern, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row()) -> Type:
  {ST.decided(matched_parts(pattern), db, u, p) == False{} : Bool}

def MatchRows(+pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>, +optional: Bool, +mandatory: Bool, +db: R.CypherDatabase, +p: S.Row(), rows: Rows(), +out: Rows()) -> Type:
  match rows:
    case Nil{}:
      {out == [] : Rows()}
    case +u <> rest:
      Sigma<&1, &1, Rows(), +o1 => Sigma<&1, &1, Rows(), +o2 => Either<&1, &1, Undecided(pattern, db, p, u), MatchRow(pattern, where_expr, optional, mandatory, db, p, u, o1)> & MatchRows(pattern, where_expr, optional, mandatory, db, p, rest, o2) & {out == List.append(&2, S.Row(), o1, o2) : Rows()}>>

# The conditions of a pattern: a value of a property map (a value) or an
# inline WHERE (a test)
type Cond is Data:
  cond{is_test: Bool, expr: A.CypherExpr}

def entry_conds(items: List<&2, A.CypherMapEntryExpr>, rest: List<&2, Cond>) -> List<&2, Cond>:
  match items:
    case Nil{}:
      rest
    case A.cypher_map_entry_expr{_, x} <> more:
      cond{False{}, x} <> entry_conds(more, rest)

def props_conds(props: Maybe<&2, A.CypherExpr>, where_expr: Maybe<&2, A.CypherExpr>, rest: List<&2, Cond>) -> List<&2, Cond>:
  match props where_expr:
    case Some{A.expr_map{items}} Some{w}:
      entry_conds(items, cond{True{}, w} <> rest)
    case Some{A.expr_map{items}} None{}:
      entry_conds(items, rest)
    case _ Some{w}:
      cond{True{}, w} <> rest
    case _ None{}:
      rest

def segments_conds(segments: List<&2, A.CypherRelationshipSegment>, rest: List<&2, Cond>) -> List<&2, Cond>:
  match segments:
    case Nil{}:
      rest
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{_, _, _, _, rp, rw}, A.cypher_node_pattern{_, _, np, nw}} <> more:
      props_conds(rp, rw, props_conds(np, nw, segments_conds(more, rest)))

def chain_conds(chain: A.CypherPatternChain, rest: List<&2, Cond>) -> List<&2, Cond>:
  match chain:
    case A.cypher_pattern_chain{A.cypher_node_pattern{_, _, np, nw}, segments}:
      props_conds(np, nw, segments_conds(segments, rest))

def parts_conds(parts: List<&2, A.CypherPatternPart>) -> List<&2, Cond>:
  match parts:
    case Nil{}:
      Nil{}
    case A.pattern_part_anonymous{chain} <> rest:
      chain_conds(chain, parts_conds(rest))
    case A.pattern_part_named{_, chain} <> rest:
      chain_conds(chain, parts_conds(rest))
    case A.pattern_part_shortest{_, _, chain} <> rest:
      chain_conds(chain, parts_conds(rest))

def CondFails(cd: Cond, +db: R.CypherDatabase, +p: S.Row(), +v: S.Row(), +c: String) -> Type:
  match cd:
    case cond{True{}, e}:
      Fails(O.on(F.meaning_here(e, db, v, p), F.a_truth), c)
    case cond{False{}, e}:
      Fails(F.meaning_here(e, db, v, p), c)

# Where the incoming row u stops the clause, with the category c: a condition
# of the pattern fails, read in a row that agrees with u whose nodes and
# relationships are the graph's (the matcher reads it in a match so far); or
# the WHERE fails on one of u's matches; or a MANDATORY MATCH finds none for u
# (EntityNotFound, as Neo4j's MANDATORY MATCH)
def MatchFailsAt(+pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>, +mandatory: Bool, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +c: String) -> Type:
  Either<&1, &1,
    Sigma<&1, &1, S.Row(), +v => S.Same(S.dom(u), u, v) & S.RowOk(db, v) & Sigma<&1, &1, Cond, +cd => S.In(Cond, cd, parts_conds(parts_of(pattern))) & CondFails(cd, db, p, v, c)>>,
    Either<&1, &1,
      Sigma<&1, &1, Rows(), +ms => S.Matches<named_parts(pattern), db, p, u, ms> & Sigma<&1, &1, S.Row(), +m => S.In(S.Row(), m, ms) & WhereFails(where_expr, db, p, m, c)>>,
      {mandatory == True{} : Bool} & Kept(pattern, where_expr, db, p, u, Nil{}) & {c == "EntityNotFound" : String}>>

def MatchClause(+pattern: A.CypherPattern, +where_expr: Maybe<&2, A.CypherExpr>, +optional: Bool, +mandatory: Bool, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows(), out: Step) -> Type:
  match out:
    case goes{db1, rows1}:
      {db1 == db : R.CypherDatabase} & Sigma<&1, &1, Rows(), +o => MatchRows(pattern, where_expr, optional, mandatory, db, p, rows, o) & Perm<S.Row(), o, rows1>>
    case stops{c}:
      Sigma<&1, &1, S.Row(), +u => S.In(S.Row(), u, rows) & Either<&1, &1, Undecided(pattern, db, p, u), MatchFailsAt(pattern, where_expr, mandatory, db, p, u, c)>>

# --- UNWIND --------------------------------------------------------------------------
# UNWIND e AS x: each row u gives a row for each item of e's list, in the
# list's order, u with x bound to it; null gives no row; any other value one
# row, as the list of it would (openCypher 9, "UNWIND"; TCK Unwind1)

# the rows give each of the names but x the same value
def SameBut(+x: String, names: List<&2, String>, +u: S.Row(), +r: S.Row()) -> Type:
  match names:
    case Nil{}:
      Unit
    case +a <> rest:
      Either<&1, &1, {String.eq(a, x) == True{} : Bool}, {F.record_get(a, u) == F.record_get(a, r) : Maybe<&2, A.CypherValue>}> & SameBut(x, rest, u, r)

# r is u with x bound to v (in a valid query x is not one of u's names:
# VariableAlreadyBound, so r is u . (x -> v), Francis et al. 6.2)
def Bound(+x: String, +v: A.CypherValue, +u: S.Row(), +r: S.Row()) -> Type:
  SameBut(x, S.dom(u), u, r) & {F.record_get(x, r) == Some{v} : Maybe<&2, A.CypherValue>} & {S.labels_in(S.dom(r), x <> S.dom(u)) == True{} : Bool}

def UnwoundItems(+x: String, items: List<&2, A.CypherValue>, +u: S.Row(), out: Rows()) -> Type:
  match items out:
    case Nil{} Nil{}:
      Unit
    case v <> vs r <> rs:
      Bound(x, v, u, r) & UnwoundItems(x, vs, u, rs)
    case _ _:
      Empty

def Unwound(+x: String, v: A.CypherValue, +u: S.Row(), +out: Rows()) -> Type:
  match v:
    case A.cypher_list{items}:
      UnwoundItems(x, items, u, out)
    case A.cypher_null{}:
      {out == [] : Rows()}
    case _:
      Sigma<&1, &1, S.Row(), +r => {out == [r] : Rows()} & Bound(x, v, u, r)>

def UnwindOf(o: O.Outcome, +x: String, +u: S.Row(), +out: Rows()) -> Type:
  match o:
    case O.gives{v}:
      Unwound(x, v, u, out)
    case O.fails{_}:
      Empty
    case O.undefined{}:
      Unit

def UnwindRows(+e: A.CypherExpr, +x: String, +db: R.CypherDatabase, +p: S.Row(), rows: Rows(), +out: Rows()) -> Type:
  match rows:
    case Nil{}:
      {out == [] : Rows()}
    case +u <> rest:
      Sigma<&1, &1, Rows(), +o1 => Sigma<&1, &1, Rows(), +o2 => UnwindOf(said(e, db, u, p), x, u, o1) & UnwindRows(e, x, db, p, rest, o2) & {out == List.append(&2, S.Row(), o1, o2) : Rows()}>>

def UnwindClause(+e: A.CypherExpr, +x: String, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows(), out: Step) -> Type:
  match out:
    case goes{db1, rows1}:
      {db1 == db : R.CypherDatabase} & Sigma<&1, &1, Rows(), +o => UnwindRows(e, x, db, p, rows, o) & Perm<S.Row(), o, rows1>>
    case stops{c}:
      Sigma<&1, &1, S.Row(), +u => S.In(S.Row(), u, rows) & Fails(said(e, db, u, p), c)>

# --- WITH and RETURN ---------------------------------------------------------------------
# A projection, without aggregation: each incoming row u gives the row of its
# items' values, named by their columns (the alias, else the item's text:
# openCypher 9, "RETURN": "the column name is the expression as written");
# DISTINCT keeps one row of each class of equivalent rows; ORDER BY puts them
# in order, seeing the items and the variables of u (openCypher 9, "ORDER BY");
# SKIP and LIMIT, integers known before the rows, cut them; WITH's WHERE then
# keeps those it holds for (ProjectionEvalLaws.projection_where_filters_last;
# the grammar: WITH ProjectionBody [Where]). `*` stands for every variable in
# scope (openCypher 9, "RETURN *"), in some order.

# a projected row and the row it is of
type Projected is Data:
  projected{row: S.Row(), from: S.Row()}

# what a projection hands on
type PStep is Data:
  done{columns: List<&2, String>, rows: Rows()}
  halts{category: String}

def rows_only(xs: List<&2, Projected>) -> Rows():
  match xs:
    case Nil{}:
      Nil{}
    case projected{r, _} <> rest:
      r <> rows_only(rest)

# where ORDER BY and WITH's WHERE look: the projected names first, then u's
def env_of(x: Projected) -> S.Row():
  match x:
    case projected{r, u}:
      List.append(&2, R.CypherBinding, r, u)

def ItemsGive(items: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +r: S.Row()) -> Type:
  match items:
    case Nil{}:
      Unit
    case A.cypher_return_item{+e, +alias, +text} <> rest:
      ValueIs(said(e, db, u, p), F.record_get(PRJ.projection_item_name(A.cypher_return_item{e, alias, text}), r)) & ItemsGive(rest, db, p, u, r)

def Built(+items: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), rows: Rows(), out: List<&2, Projected>) -> Type:
  match rows out:
    case Nil{} Nil{}:
      Unit
    case +u <> rest projected{+r, w} <> more:
      {w == u : S.Row()} & ItemsGive(items, db, p, u, r) & {S.labels_in(S.dom(r), PRJ.projection_columns(items)) == True{} : Bool} & Built(items, db, p, rest, more)
    case _ _:
      Empty

# equivalence (openCypher 9 / CIP2016-06-14 "Equality and equivalence"): =,
# except that null is equivalent to null and NaN to NaN, in lists too
def truly(o: O.Outcome) -> Bool:
  match o:
    case O.gives{A.cypher_bool{True{}}}:
      True{}
    case _:
      False{}

def equiv(+a: A.CypherValue, +b: A.CypherValue) -> Bool:
  match a b:
    case A.cypher_null{} A.cypher_null{}:
      True{}
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}}:
      True{}
    case A.cypher_list{x <> xs} A.cypher_list{y <> ys}:
      Bool.and(equiv(x, y), equiv(A.cypher_list{xs}, A.cypher_list{ys}))
    case A.cypher_float{+x} A.cypher_float{+y}:
      Bool.or(Bool.and(FL.is_nan(x), FL.is_nan(y)), truly(FQ.v_eq(A.cypher_float{x}, A.cypher_float{y})))
    case _ _:
      truly(FQ.v_eq(a, b))

def maybe_equiv(a: Maybe<&2, A.CypherValue>, b: Maybe<&2, A.CypherValue>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      equiv(x, y)
    case None{} None{}:
      True{}
    case _ _:
      False{}

def same_cols(cols: List<&2, String>, +r: S.Row(), +s: S.Row()) -> Bool:
  match cols:
    case Nil{}:
      True{}
    case +c <> rest:
      Bool.and(maybe_equiv(F.record_get(c, r), F.record_get(c, s)), same_cols(rest, r, s))

def seen(+cols: List<&2, String>, +r: S.Row(), xs: List<&2, Projected>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case projected{s, _} <> rest:
      Bool.or(same_cols(cols, r, s), seen(cols, r, rest))

def row_of(x: Projected) -> S.Row():
  match x:
    case projected{r, _}:
      r

# out is xs, in order, less every row equivalent to one kept before it
def Distinct.go(+cols: List<&2, String>, xs: List<&2, Projected>, +kept: List<&2, Projected>, out: List<&2, Projected>) -> Type:
  match xs out:
    case Nil{} Nil{}:
      Unit
    case Nil{} _ <> _:
      Empty
    case +x <> rest Nil{}:
      {seen(cols, row_of(x), kept) == True{} : Bool} & Distinct.go(cols, rest, kept, Nil{})
    case +x <> rest +y <> +more:
      Either<&1, &1, {x == y : Projected} & {seen(cols, row_of(x), kept) == False{} : Bool} & Distinct.go(cols, rest, x <> kept, more), {seen(cols, row_of(x), kept) == True{} : Bool} & Distinct.go(cols, rest, kept, y <> more)>

def Distinct(distinct: Bool, +cols: List<&2, String>, +xs: List<&2, Projected>, +out: List<&2, Projected>) -> Type:
  match distinct:
    case False{}:
      {out == xs : List<&2, Projected>}
    case True{}:
      Distinct.go(cols, xs, Nil{}, out)

# Orderability (CIP2016-06-14, "Orderability", ascending): maps, nodes,
# relationships, lists, paths, points, date-times, local date-times, dates,
# times, local times, durations, strings, byte strings, booleans, numbers, and
# null last. Within a type: numbers by value with NaN after every number,
# false before true, strings by code point, instants in time (FormalOrder),
# lists in dictionary order (a list before its extensions); the order of two
# maps, nodes, relationships, paths, points, byte strings or durations is the
# implementation's (None: any order is right).
def rank(v: A.CypherValue) -> U32:
  match v:
    case A.cypher_map{_}:
      0
    case A.cypher_node{_}:
      1
    case A.cypher_relationship{_}:
      2
    case A.cypher_list{_}:
      3
    case A.cypher_path{_}:
      4
    case A.cypher_point{_}:
      5
    case A.cypher_datetime{_, _, _, _}:
      6
    case A.cypher_local_datetime{_, _}:
      7
    case A.cypher_date{_}:
      8
    case A.cypher_time{_, _}:
      9
    case A.cypher_local_time{_}:
      10
    case A.cypher_duration{_}:
      11
    case A.cypher_string{_}:
      12
    case A.cypher_bytes{_}:
      13
    case A.cypher_bool{_}:
      14
    case A.cypher_integer{_}:
      15
    case A.cypher_float{_}:
      15
    case A.cypher_null{}:
      16

def is_nan(v: A.CypherValue) -> Bool:
  match v:
    case A.cypher_float{x}:
      FL.is_nan(x)
    case _:
      False{}

def nan_order(a: Bool, b: Bool) -> Cmp:
  match a b:
    case True{} True{}:
      EQ{}
    case True{} False{}:
      GT{}
    case False{} _:
      LT{}

def of_standing(m: Maybe<&2, FO.Standing>, na: Bool, nb: Bool) -> Maybe<&2, Cmp>:
  match m:
    case Some{FO.before{}}:
      Some{LT{}}
    case Some{FO.same{}}:
      Some{EQ{}}
    case Some{FO.after{}}:
      Some{GT{}}
    case Some{FO.unordered{}}:
      Some{nan_order(na, nb)}
    case _:
      None{}

def within(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, Cmp>:
  match a b:
    case A.cypher_null{} A.cypher_null{}:
      Some{EQ{}}
    case A.cypher_duration{_} A.cypher_duration{_}:
      None{}
    case _ _:
      of_standing(FO.stand(a, b), is_nan(a), is_nan(b))

def by_rank(c: Cmp, +a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, Cmp>:
  match c:
    case LT{}:
      Some{LT{}}
    case GT{}:
      Some{GT{}}
    case EQ{}:
      within(a, b)

def rank_cmp(+x: U32, +y: U32) -> Cmp:
  Bool.pick(Cmp, U32.is_lt(x, y), LT{}, Bool.pick(Cmp, U32.is_lt(y, x), GT{}, EQ{}))

def lex(first: Maybe<&2, Cmp>, rest: Maybe<&2, Cmp>) -> Maybe<&2, Cmp>:
  match first:
    case Some{EQ{}}:
      rest
    case Some{c}:
      Some{c}
    case None{}:
      None{}

def order_of(+a: A.CypherValue, +b: A.CypherValue) -> Maybe<&2, Cmp>:
  match a b:
    case A.cypher_list{Nil{}} A.cypher_list{Nil{}}:
      Some{EQ{}}
    case A.cypher_list{Nil{}} A.cypher_list{_ <> _}:
      Some{LT{}}
    case A.cypher_list{_ <> _} A.cypher_list{Nil{}}:
      Some{GT{}}
    case A.cypher_list{x <> xs} A.cypher_list{y <> ys}:
      lex(order_of(x, y), order_of(A.cypher_list{xs}, A.cypher_list{ys}))
    case _ _:
      by_rank(rank_cmp(rank(a), rank(b)), a, b)

def flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def directed(d: A.CypherSortOrder, m: Maybe<&2, Cmp>) -> Maybe<&2, Cmp>:
  match d m:
    case A.sort_descending{} Some{c}:
      Some{flip(c)}
    case _ _:
      m

def CmpThen(m: Maybe<&2, Cmp>, then: Type) -> Type:
  match m:
    case Some{LT{}}:
      Unit
    case Some{EQ{}}:
      then
    case Some{GT{}}:
      Empty
    case None{}:
      Unit

# keys with no value (no meaning) put no condition on the order
def KeyThen(d: A.CypherSortOrder, ma: Maybe<&2, A.CypherValue>, mb: Maybe<&2, A.CypherValue>, then: Type) -> Type:
  match ma mb:
    case Some{a} Some{b}:
      CmpThen(directed(d, order_of(a, b)), then)
    case _ _:
      Unit

# a row with env ea may come just before one with env eb
def InOrder(order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), +ea: S.Row(), +eb: S.Row()) -> Type:
  match order:
    case Nil{}:
      Unit
    case A.cypher_sort_item{+e, d} <> rest:
      KeyThen(d, value_here(e, db, ea, p), value_here(e, db, eb, p), InOrder(rest, db, p, ea, eb))

def Sorted.go(xs: List<&2, Projected>, +order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), +x: Projected) -> Type:
  match xs:
    case Nil{}:
      Unit
    case +y <> rest:
      InOrder(order, db, p, env_of(x), env_of(y)) & Sorted.go(rest, order, db, p, y)

def Sorted(+order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), xs: List<&2, Projected>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case x <> rest:
      Sorted.go(rest, order, db, p, x)

# SKIP and LIMIT: a non-negative integer, read before any row (openCypher 9;
# TCK ReturnSkipLimit1-3); None: no bound
def w64_nat(w: W.W64) -> Nat:
  match w:
    case W.W64{hi, lo}:
      Nat.add(Nat.mul(U32.to_nat(hi), 1n+4294967295n), U32.to_nat(lo))

def CountOf(o: O.Outcome, n: Maybe<&2, Nat>) -> Type:
  match o:
    case O.gives{A.cypher_integer{+w}}:
      {W.i64_is_neg(w) == False{} : Bool} & {n == Some{w64_nat(w)} : Maybe<&2, Nat>}
    case O.undefined{}:
      Unit
    case _:
      Empty

def Count(+db: R.CypherDatabase, +p: S.Row(), e: Maybe<&2, A.CypherExpr>, n: Maybe<&2, Nat>) -> Type:
  match e:
    case None{}:
      {n == None{} : Maybe<&2, Nat>}
    case Some{x}:
      CountOf(said(x, db, Nil{}, p), n)

# a SKIP or LIMIT that is no non-negative integer: a negative integer or a
# float is a SyntaxError (TCK ReturnSkipLimit1 [8], ReturnSkipLimit2 [9]:
# NegativeIntegerArgument, InvalidArgumentType), another value a TypeError
def BadCount(o: O.Outcome, +c: String) -> Type:
  match o:
    case O.fails{k}:
      {k == c : String}
    case O.gives{A.cypher_integer{w}}:
      {W.i64_is_neg(w) == True{} : Bool} & {c == "SyntaxError" : String}
    case O.gives{A.cypher_float{_}}:
      {c == "SyntaxError" : String}
    case O.gives{A.cypher_null{}}:
      {c == "TypeError" : String}
    case O.gives{_}:
      {c == "TypeError" : String}
    case O.undefined{}:
      Unit

def CountFails(+db: R.CypherDatabase, +p: S.Row(), e: Maybe<&2, A.CypherExpr>, +c: String) -> Type:
  match e:
    case None{}:
      Empty
    case Some{x}:
      BadCount(said(x, db, Nil{}, p), c)

def page(skip: Maybe<&2, Nat>, limit: Maybe<&2, Nat>, xs: List<&2, Projected>) -> List<&2, Projected>:
  match skip limit:
    case None{} None{}:
      xs
    case Some{s} None{}:
      List.drop(&2, Projected, xs, s)
    case None{} Some{l}:
      List.take(&2, Projected, xs, l)
    case Some{s} Some{l}:
      List.take(&2, Projected, List.drop(&2, Projected, xs, s), l)

def FilterP(+w: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), xs: List<&2, Projected>, kept: List<&2, Projected>) -> Type:
  match xs kept:
    case Nil{} Nil{}:
      Unit
    case Nil{} _ <> _:
      Empty
    case +x <> rest Nil{}:
      DroppedBy(w, db, p, env_of(x)) & FilterP(w, db, p, rest, Nil{})
    case +x <> rest +k <> +more:
      Either<&1, &1, {x == k : Projected} & KeptBy(w, db, p, env_of(x)) & FilterP(w, db, p, rest, more), DroppedBy(w, db, p, env_of(x)) & FilterP(w, db, p, rest, k <> more)>

def SortFails(order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), +env: S.Row(), +c: String) -> Type:
  match order:
    case Nil{}:
      Empty
    case A.cypher_sort_item{e, _} <> rest:
      Either<&1, &1, Fails(said(e, db, env, p), c), SortFails(rest, db, p, env, c)>

def ItemFails(items: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +c: String) -> Type:
  match items:
    case Nil{}:
      Empty
    case A.cypher_return_item{e, _, _} <> rest:
      Either<&1, &1, Fails(said(e, db, u, p), c), ItemFails(rest, db, p, u, c)>

def Plain(+distinct: Bool, +items: List<&2, A.CypherReturnItem>, +where_expr: Maybe<&2, A.CypherExpr>, +order: List<&2, A.CypherSortItem>, +skip: Maybe<&2, A.CypherExpr>, +limit: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows(), out: PStep) -> Type:
  match out:
    case done{cols, rows1}:
      {cols == PRJ.projection_columns(items) : List<&2, String>}
        & Sigma<&1, &1, List<&2, Projected>, +b => Built(items, db, p, rows, b)
        & Sigma<&1, &1, List<&2, Projected>, +d => Distinct(distinct, PRJ.projection_columns(items), b, d)
        & Sigma<&1, &1, List<&2, Projected>, +o => Perm<Projected, d, o> & Sorted(order, db, p, o)
        & Sigma<&1, &1, Maybe<&2, Nat>, +sk => Count(db, p, skip, sk)
        & Sigma<&1, &1, Maybe<&2, Nat>, +li => Count(db, p, limit, li)
        & Sigma<&1, &1, List<&2, Projected>, +f => FilterP(where_expr, db, p, page(sk, li, o), f) & {rows1 == rows_only(f) : Rows()}>>>>>>
    case halts{c}:
      Either<&1, &1, Sigma<&1, &1, S.Row(), +u => S.In(S.Row(), u, rows) & ItemFails(items, db, p, u, c)>,
        Either<&1, &1, Either<&1, &1, CountFails(db, p, skip, c), CountFails(db, p, limit, c)>,
          Sigma<&1, &1, List<&2, Projected>, +b => Built(items, db, p, rows, b) & Sigma<&1, &1, Projected, +x => S.In(Projected, x, b) & Either<&1, &1, SortFails(order, db, p, env_of(x), c), WhereFails(where_expr, db, p, env_of(x), c)>>>>>

# --- With aggregation ----------------------------------------------------------------
# CIP2021-07-07 ("Grouping key and aggregation expressions"): an item holding
# no aggregating function is a grouping key; one that holds some, agg(preEx),
# is an aggregate. The incoming rows are split into groups, one for each class
# of rows whose keys are equivalent (openCypher 9, "Aggregation": "keys are
# compared using equivalence"); with no key, all the rows are one group, even
# none (RETURN count(*) over no rows gives 0). Each group gives one row: a key
# has its value in a row of the group; an aggregate's value is its expression
# with each agg(preEx) replaced by agg over the group's values of preEx (the
# rewrite PRE_PROJ, AGGR, POST_PROJ of the CIP), read in a row of the group (the
# CIP's syntax restriction makes the rest constant on the group). ORDER BY
# reads its keys the same way, so ORDER BY avg(x) + 1 sorts by the group's
# average (TCK ReturnOrderBy6). DISTINCT, SKIP, LIMIT and WITH's WHERE then act
# as without aggregation.
#
# An aggregation over the group (openCypher 9, "Aggregation"): the candidate
# values are preEx in each row of the group; the aggregated values are those
# that are not null, with DISTINCT one of each class of equivalent ones. Then:
# count: how many (count(*): how many rows); collect: the list of them, in any
# order; min and max: the least and greatest by orderability (CIP2016-06-14;
# TCK Aggregation2: max of 1, 'a', [1, 2], 0.2, 'b' is 1); sum: their sum,
# added in any order (floats differ by the order), 0 for none; avg: the sum
# as a float, added in any order, divided by how many, null for none. sum and
# avg of values that are not all numbers fail (TypeError), except durations,
# whose sum and avg are not written here (as stDev, stDevP, percentileDisc and
# percentileCont): any value is right for them.

def is_agg(+name: String) -> Bool:
  E.is_aggregate(String.to_lower(name))

def app_x(xs: List<&2, A.CypherExpr>, ys: List<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  List.append(&2, A.CypherExpr, xs, ys)

# the aggregating calls of an expression, left to right
def aggs_in(m: Maybe<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match m:
    case None{}:
      Nil{}
    case Some{e}:
      match e:
        case A.expr_count_star{}:
          [A.expr_count_star{}]
        case A.expr_property{base, _}:
          aggs_in(Some{base})
        case A.expr_label_test{base, _}:
          aggs_in(Some{base})
        case A.expr_index{base, index}:
          app_x(aggs_in(Some{base}), aggs_in(Some{index}))
        case A.expr_slice{base, start, end, step}:
          app_x(aggs_in(Some{base}), app_x(aggs_in(start), app_x(aggs_in(end), aggs_in(step))))
        case A.expr_unary{_, arg}:
          aggs_in(Some{arg})
        case A.expr_binary{_, left, right}:
          app_x(aggs_in(Some{left}), aggs_in(Some{right}))
        case A.expr_function{+name, Nil{}, +distinct}:
          Bool.pick(List<&2, A.CypherExpr>, is_agg(name), [A.expr_function{name, Nil{}, distinct}], Nil{})
        case A.expr_function{+name, +arg <> +rest, +distinct}:
          Bool.pick(List<&2, A.CypherExpr>, is_agg(name), [A.expr_function{name, arg <> rest, distinct}], app_x(aggs_in(Some{arg}), aggs_in(Some{A.expr_function{name, rest, distinct}})))
        case A.expr_case{input, Nil{}, fallback}:
          app_x(aggs_in(input), aggs_in(fallback))
        case A.expr_case{input, A.cypher_case_branch{value, when, then} <> rest, fallback}:
          app_x(aggs_in(value), app_x(aggs_in(Some{when}), app_x(aggs_in(Some{then}), aggs_in(Some{A.expr_case{input, rest, fallback}}))))
        case A.expr_list{item <> rest}:
          app_x(aggs_in(Some{item}), aggs_in(Some{A.expr_list{rest}}))
        case A.expr_map{A.cypher_map_entry_expr{_, value} <> rest}:
          app_x(aggs_in(Some{value}), aggs_in(Some{A.expr_map{rest}}))
        case A.expr_list_comprehension{_, list, where_expr, projection}:
          app_x(aggs_in(Some{list}), app_x(aggs_in(where_expr), aggs_in(Some{projection})))
        case A.expr_quantifier{_, _, list, where_expr}:
          app_x(aggs_in(Some{list}), aggs_in(Some{where_expr}))
        case A.expr_pattern_comprehension{_, _, where_expr, projection}:
          app_x(aggs_in(where_expr), aggs_in(Some{projection}))
        case A.expr_reduce{_, init, _, list, expression}:
          app_x(aggs_in(Some{init}), app_x(aggs_in(Some{list}), aggs_in(Some{expression})))
        case _:
          Nil{}

def is_cons_x(xs: List<&2, A.CypherExpr>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case _ <> _:
      True{}

def holds_agg(m: Maybe<&2, A.CypherExpr>) -> Bool:
  is_cons_x(aggs_in(m))

# the values left after those of m's aggregating calls
def after(+m: Maybe<&2, A.CypherExpr>, vs: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  List.drop(&2, A.CypherValue, vs, List.length(&2, A.CypherExpr, aggs_in(m)))

def first_v(vs: List<&2, A.CypherValue>) -> A.CypherValue:
  match vs:
    case Nil{}:
      A.cypher_null{}
    case v <> _:
      v

def one(m: Maybe<&2, A.CypherExpr>) -> A.CypherExpr:
  match m:
    case None{}:
      A.expr_literal{A.cypher_null{}}
    case Some{e}:
      e

def args_of(m: Maybe<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match m:
    case Some{A.expr_function{_, args, _}}:
      args
    case _:
      Nil{}

def items_of(m: Maybe<&2, A.CypherExpr>) -> List<&2, A.CypherExpr>:
  match m:
    case Some{A.expr_list{items}}:
      items
    case _:
      Nil{}

def entries_of(m: Maybe<&2, A.CypherExpr>) -> List<&2, A.CypherMapEntryExpr>:
  match m:
    case Some{A.expr_map{entries}}:
      entries
    case _:
      Nil{}

def case_input(m: Maybe<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr>:
  match m:
    case Some{A.expr_case{input, _, _}}:
      input
    case _:
      None{}

def case_branches(m: Maybe<&2, A.CypherExpr>) -> List<&2, A.CypherCaseBranch>:
  match m:
    case Some{A.expr_case{_, branches, _}}:
      branches
    case _:
      Nil{}

def case_fallback(m: Maybe<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr>:
  match m:
    case Some{A.expr_case{_, _, fallback}}:
      fallback
    case _:
      None{}

# m with its aggregating calls, left to right, replaced by the values vs (the
# CIP's POST_PROJ)
def with_aggs(m: Maybe<&2, A.CypherExpr>, +vs: List<&2, A.CypherValue>) -> Maybe<&2, A.CypherExpr>:
  match m:
    case None{}:
      None{}
    case Some{e}:
      match e:
        case A.expr_count_star{}:
          Some{A.expr_literal{first_v(vs)}}
        case A.expr_property{base, k}:
          Some{A.expr_property{one(with_aggs(Some{base}, vs)), k}}
        case A.expr_label_test{base, label}:
          Some{A.expr_label_test{one(with_aggs(Some{base}, vs)), label}}
        case A.expr_index{+base, index}:
          Some{A.expr_index{one(with_aggs(Some{base}, vs)), one(with_aggs(Some{index}, after(Some{base}, vs)))}}
        case A.expr_slice{+base, +start, +end, step}:
          Some{A.expr_slice{one(with_aggs(Some{base}, vs)), with_aggs(start, after(Some{base}, vs)), with_aggs(end, after(start, after(Some{base}, vs))), with_aggs(step, after(end, after(start, after(Some{base}, vs))))}}
        case A.expr_unary{op, arg}:
          Some{A.expr_unary{op, one(with_aggs(Some{arg}, vs))}}
        case A.expr_binary{op, +left, right}:
          Some{A.expr_binary{op, one(with_aggs(Some{left}, vs)), one(with_aggs(Some{right}, after(Some{left}, vs)))}}
        case A.expr_function{+name, Nil{}, +distinct}:
          Bool.pick(Maybe<&2, A.CypherExpr>, is_agg(name), Some{A.expr_literal{first_v(vs)}}, Some{A.expr_function{name, Nil{}, distinct}})
        case A.expr_function{+name, +arg <> +rest, +distinct}:
          Bool.pick(Maybe<&2, A.CypherExpr>, is_agg(name), Some{A.expr_literal{first_v(vs)}}, Some{A.expr_function{name, one(with_aggs(Some{arg}, vs)) <> args_of(with_aggs(Some{A.expr_function{name, rest, distinct}}, after(Some{arg}, vs))), distinct}})
        case A.expr_case{+input, Nil{}, fallback}:
          Some{A.expr_case{with_aggs(input, vs), Nil{}, with_aggs(fallback, after(input, vs))}}
        case A.expr_case{input, A.cypher_case_branch{+value, +when, +then} <> rest, fallback}:
          +r = with_aggs(Some{A.expr_case{input, rest, fallback}}, after(Some{then}, after(Some{when}, after(value, vs))))
          Some{A.expr_case{case_input(r), A.cypher_case_branch{with_aggs(value, vs), one(with_aggs(Some{when}, after(value, vs))), one(with_aggs(Some{then}, after(Some{when}, after(value, vs))))} <> case_branches(r), case_fallback(r)}}
        case A.expr_list{+item <> rest}:
          Some{A.expr_list{one(with_aggs(Some{item}, vs)) <> items_of(with_aggs(Some{A.expr_list{rest}}, after(Some{item}, vs)))}}
        case A.expr_map{A.cypher_map_entry_expr{k, +value} <> rest}:
          Some{A.expr_map{A.cypher_map_entry_expr{k, one(with_aggs(Some{value}, vs))} <> entries_of(with_aggs(Some{A.expr_map{rest}}, after(Some{value}, vs)))}}
        case A.expr_list_comprehension{x, +list, +where_expr, projection}:
          Some{A.expr_list_comprehension{x, one(with_aggs(Some{list}, vs)), with_aggs(where_expr, after(Some{list}, vs)), one(with_aggs(Some{projection}, after(where_expr, after(Some{list}, vs))))}}
        case A.expr_quantifier{kind, x, +list, where_expr}:
          Some{A.expr_quantifier{kind, x, one(with_aggs(Some{list}, vs)), one(with_aggs(Some{where_expr}, after(Some{list}, vs)))}}
        case A.expr_pattern_comprehension{x, pattern, +where_expr, projection}:
          Some{A.expr_pattern_comprehension{x, pattern, with_aggs(where_expr, vs), one(with_aggs(Some{projection}, after(where_expr, vs)))}}
        case A.expr_reduce{a, +init, x, +list, expression}:
          Some{A.expr_reduce{a, one(with_aggs(Some{init}, vs)), x, one(with_aggs(Some{list}, after(Some{init}, vs))), one(with_aggs(Some{expression}, after(Some{list}, after(Some{init}, vs))))}}
        case other:
          Some{other}

# --- One aggregation over a group

# cs: preEx in each row of g, where each has a value
def Cands(+pre: A.CypherExpr, +db: R.CypherDatabase, +p: S.Row(), g: Rows(), cs: List<&2, A.CypherValue>) -> Type:
  match g cs:
    case Nil{} Nil{}:
      Unit
    case u <> rest c <> more:
      {said(pre, db, u, p) == O.gives{c} : O.Outcome} & Cands(pre, db, p, rest, more)
    case _ _:
      Empty

def non_null(cs: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match cs:
    case Nil{}:
      Nil{}
    case A.cypher_null{} <> rest:
      non_null(rest)
    case c <> rest:
      c <> non_null(rest)

def vseen(+v: A.CypherValue, kept: List<&2, A.CypherValue>) -> Bool:
  match kept:
    case Nil{}:
      False{}
    case k <> rest:
      Bool.or(equiv(v, k), vseen(v, rest))

# out is xs, in order, less every value equivalent to one kept before it
def Distinct1.go(xs: List<&2, A.CypherValue>, +kept: List<&2, A.CypherValue>, out: List<&2, A.CypherValue>) -> Type:
  match xs out:
    case Nil{} Nil{}:
      Unit
    case Nil{} _ <> _:
      Empty
    case +x <> rest Nil{}:
      {vseen(x, kept) == True{} : Bool} & Distinct1.go(rest, kept, Nil{})
    case +x <> rest +y <> +more:
      Either<&1, &1, {x == y : A.CypherValue} & {vseen(x, kept) == False{} : Bool} & Distinct1.go(rest, x <> kept, more), {vseen(x, kept) == True{} : Bool} & Distinct1.go(rest, kept, y <> more)>

# the aggregated values: those not null, with DISTINCT one of each class of
# equivalent ones (the first, as UNION's Dedup)
def Aggregated(distinct: Bool, +cs: List<&2, A.CypherValue>, +agg: List<&2, A.CypherValue>) -> Type:
  match distinct:
    case False{}:
      {agg == non_null(cs) : List<&2, A.CypherValue>}
    case True{}:
      Distinct1.go(non_null(cs), Nil{}, agg)

def how_many_v(vs: List<&2, A.CypherValue>) -> U32:
  match vs:
    case Nil{}:
      0
    case _ <> rest:
      U32.add(1, how_many_v(rest))

def count_value(n: U32) -> A.CypherValue:
  A.cypher_integer{W.W64{0, n}}

def is_number(v: A.CypherValue) -> Bool:
  match v:
    case A.cypher_integer{_}:
      True{}
    case A.cypher_float{_}:
      True{}
    case _:
      False{}

def is_duration(v: A.CypherValue) -> Bool:
  match v:
    case A.cypher_duration{_}:
      True{}
    case _:
      False{}

def all_numbers(vs: List<&2, A.CypherValue>) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case v <> rest:
      Bool.and(is_number(v), all_numbers(rest))

def all_durations(vs: List<&2, A.CypherValue>) -> Bool:
  match vs:
    case Nil{}:
      True{}
    case v <> rest:
      Bool.and(is_duration(v), all_durations(rest))

# acc + the values, one after the other (Cypher's +)
def sum_go(vs: List<&2, A.CypherValue>, acc: O.Outcome) -> O.Outcome:
  match vs:
    case Nil{}:
      acc
    case v <> rest:
      sum_go(rest, O.on(acc, a => F.v_binary(A.binary_add{}, a, O.gives{v})))

# w is strictly before v (min: is_max False) or after it (max)
def beyond(is_max: Bool, m: Maybe<&2, Cmp>) -> Bool:
  match is_max m:
    case False{} Some{LT{}}:
      True{}
    case True{} Some{GT{}}:
      True{}
    case _ _:
      False{}

# no value of vs is before v (min), or after it (max), by orderability
def NoneBeyond(+is_max: Bool, +v: A.CypherValue, vs: List<&2, A.CypherValue>) -> Type:
  match vs:
    case Nil{}:
      Unit
    case w <> rest:
      {beyond(is_max, order_of(w, v)) == False{} : Bool} & NoneBeyond(is_max, v, rest)

def Extreme(+is_max: Bool, +agg: List<&2, A.CypherValue>, +v: A.CypherValue) -> Type:
  match agg:
    case Nil{}:
      {v == A.cypher_null{} : A.CypherValue}
    case _ <> _:
      S.In(A.CypherValue, v, agg) & NoneBeyond(is_max, v, agg)

# sum and avg: numbers (any order of addition), durations (not written), or a
# TypeError
def Summed(+agg: List<&2, A.CypherValue>, k: Type) -> Type:
  Bool.pick(Type, all_numbers(agg), k, Bool.pick(Type, all_durations(agg), Unit, Empty))

def float_zero() -> A.CypherValue:
  A.cypher_float{FL.zero(False{})}

def AggResult(lower: String, +agg: List<&2, A.CypherValue>, +v: A.CypherValue) -> Type:
  match lower:
    case "count":
      {v == count_value(how_many_v(agg)) : A.CypherValue}
    case "collect":
      Sigma<&1, &1, List<&2, A.CypherValue>, +o => Perm<A.CypherValue, agg, o> & {v == A.cypher_list{o} : A.CypherValue}>
    case "min":
      Extreme(False{}, agg, v)
    case "max":
      Extreme(True{}, agg, v)
    case "sum":
      Summed(agg, Sigma<&1, &1, List<&2, A.CypherValue>, +o => Perm<A.CypherValue, agg, o> & {sum_go(o, O.gives{count_value(0)}) == O.gives{v} : O.Outcome}>)
    case "avg":
      match agg:
        case Nil{}:
          {v == A.cypher_null{} : A.CypherValue}
        case +a <> +more:
          Summed(a <> more, Sigma<&1, &1, List<&2, A.CypherValue>, +o => Perm<A.CypherValue, a <> more, o> & {O.on(sum_go(o, O.gives{float_zero()}), s => F.v_binary(A.binary_div{}, s, O.gives{count_value(how_many_v(a <> more))})) == O.gives{v} : O.Outcome}>)
    case _:
      Unit

def arg_of(args: List<&2, A.CypherExpr>) -> A.CypherExpr:
  match args:
    case Nil{}:
      A.expr_literal{A.cypher_null{}}
    case a <> _:
      a

# v is the aggregating call c over the group g (any value where preEx has no
# meaning in a row of g)
def AggGives(c: A.CypherExpr, +db: R.CypherDatabase, +p: S.Row(), +g: Rows(), +v: A.CypherValue) -> Type:
  match c:
    case A.expr_count_star{}:
      {v == count_value(F.how_many(g)) : A.CypherValue}
    case A.expr_function{name, +args, distinct}:
      Either<&1, &1,
        Sigma<&1, &1, S.Row(), +u => S.In(S.Row(), u, g) & {said(arg_of(args), db, u, p) == O.undefined{} : O.Outcome}>,
        Sigma<&1, &1, List<&2, A.CypherValue>, +cs => Cands(arg_of(args), db, p, g, cs) & Sigma<&1, &1, List<&2, A.CypherValue>, +agg => Aggregated(distinct, cs, agg) & AggResult(String.to_lower(name), agg, v)>>>
    case _:
      Unit

def AggsGive(calls: List<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), +g: Rows(), vs: List<&2, A.CypherValue>) -> Type:
  match calls vs:
    case Nil{} Nil{}:
      Unit
    case c <> rest v <> more:
      AggGives(c, db, p, g, v) & AggsGive(rest, db, p, g, more)
    case _ _:
      Empty

# what an expression gives on a group, read in its row h
def OnGroup(+e: A.CypherExpr, +db: R.CypherDatabase, +p: S.Row(), +g: Rows(), +h: S.Row(), K: O.Outcome -> Type) -> Type:
  Sigma<&1, &1, List<&2, A.CypherValue>, +vs => AggsGive(aggs_in(Some{e}), db, p, g, vs) & K(said(one(with_aggs(Some{e}, vs)), db, h, p))>

# --- Groups

def key_items(items: List<&2, A.CypherReturnItem>) -> List<&2, A.CypherReturnItem>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_return_item{+e, +alias, +text} <> rest:
      List.append(&2, A.CypherReturnItem, Bool.pick(List<&2, A.CypherReturnItem>, holds_agg(Some{e}), Nil{}, [A.cypher_return_item{e, alias, text}]), key_items(rest))

def SameKey(a: O.Outcome, b: O.Outcome) -> Type:
  match a b:
    case O.gives{x} O.gives{y}:
      {equiv(x, y) == True{} : Bool}
    case O.fails{_} _:
      Empty
    case _ O.fails{_}:
      Empty
    case _ _:
      Unit

# u and v have equivalent keys
def KeysAgree(keys: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +v: S.Row()) -> Type:
  match keys:
    case Nil{}:
      Unit
    case A.cypher_return_item{+e, _, _} <> rest:
      SameKey(said(e, db, u, p), said(e, db, v, p)) & KeysAgree(rest, db, p, u, v)

def OtherKey(a: O.Outcome, b: O.Outcome) -> Type:
  match a b:
    case O.gives{x} O.gives{y}:
      {equiv(x, y) == False{} : Bool}
    case O.undefined{} _:
      Unit
    case _ O.undefined{}:
      Unit
    case _ _:
      Empty

# u and v have a key that is not equivalent
def KeysDiffer(keys: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +v: S.Row()) -> Type:
  match keys:
    case Nil{}:
      Empty
    case A.cypher_return_item{+e, _, _} <> rest:
      Either<&1, &1, OtherKey(said(e, db, u, p), said(e, db, v, p)), KeysDiffer(rest, db, p, u, v)>

def head_row(g: Rows()) -> S.Row():
  match g:
    case Nil{}:
      Nil{}
    case u <> _:
      u

def AllAgree(+keys: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), +h: S.Row(), g: Rows()) -> Type:
  match g:
    case Nil{}:
      Unit
    case +u <> rest:
      KeysAgree(keys, db, p, h, u) & AllAgree(keys, db, p, h, rest)

def AllDiffer(+keys: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), +h: S.Row(), gs: List<&2, Rows()>) -> Type:
  match gs:
    case Nil{}:
      Unit
    case g <> rest:
      KeysDiffer(keys, db, p, h, head_row(g)) & AllDiffer(keys, db, p, h, rest)

# gs: the groups, each one non-empty class of rows with equivalent keys
def Classes(+keys: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), gs: List<&2, Rows()>) -> Type:
  match gs:
    case Nil{}:
      Unit
    case +g <> +rest:
      NonEmpty(g) & AllAgree(keys, db, p, head_row(g), g) & AllDiffer(keys, db, p, head_row(g), rest) & Classes(keys, db, p, rest)

def concat_rows(gs: List<&2, Rows()>) -> Rows():
  match gs:
    case Nil{}:
      Nil{}
    case g <> rest:
      List.append(&2, S.Row(), g, concat_rows(rest))

# the groups of the rows: a partition (a bag: each row in one group, Perm);
# with no key, one group of all the rows
def Groups(+keys: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows(), gs: List<&2, Rows()>) -> Type:
  match keys:
    case Nil{}:
      Sigma<&1, &1, Rows(), +g => Perm<S.Row(), rows, g> & {gs == [g] : List<&2, Rows()>}>
    case _ <> _:
      Perm<S.Row(), rows, concat_rows(gs)> & Classes(keys, db, p, gs)

# --- A group's row, and its sort keys

def GItemsGive(items: List<&2, A.CypherReturnItem>, +db: R.CypherDatabase, +p: S.Row(), +g: Rows(), +r: S.Row()) -> Type:
  match items:
    case Nil{}:
      Unit
    case A.cypher_return_item{+e, +alias, +text} <> rest:
      OnGroup(e, db, p, g, head_row(g), o => ValueIs(o, F.record_get(PRJ.projection_item_name(A.cypher_return_item{e, alias, text}), r))) & GItemsGive(rest, db, p, g, r)

# a grouped row: the projected row, and its sort keys' values (None: no meaning)
type GRow is Data:
  grow{x: Projected, keys: List<&2, Maybe<&2, A.CypherValue>>}

def KeysGive(order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), +g: Rows(), +r: S.Row(), ks: List<&2, Maybe<&2, A.CypherValue>>) -> Type:
  match order ks:
    case Nil{} Nil{}:
      Unit
    case A.cypher_sort_item{+e, _} <> rest k <> more:
      OnGroup(e, db, p, g, List.append(&2, R.CypherBinding, r, head_row(g)), o => {k == O.value_of(o) : Maybe<&2, A.CypherValue>}) & KeysGive(rest, db, p, g, r, more)
    case _ _:
      Empty

def GBuilt(+items: List<&2, A.CypherReturnItem>, +order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), gs: List<&2, Rows()>, out: List<&2, GRow>) -> Type:
  match gs out:
    case Nil{} Nil{}:
      Unit
    case +g <> rest grow{projected{+r, w}, ks} <> more:
      {w == head_row(g) : S.Row()} & GItemsGive(items, db, p, g, r) & {S.labels_in(S.dom(r), PRJ.projection_columns(items)) == True{} : Bool} & KeysGive(order, db, p, g, r, ks) & GBuilt(items, order, db, p, rest, more)
    case _ _:
      Empty

def gx(x: GRow) -> Projected:
  match x:
    case grow{p, _}:
      p

def gxs(xs: List<&2, GRow>) -> List<&2, Projected>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      gx(x) <> gxs(rest)

def KeysThen(order: List<&2, A.CypherSortItem>, ka: List<&2, Maybe<&2, A.CypherValue>>, kb: List<&2, Maybe<&2, A.CypherValue>>) -> Type:
  match order ka kb:
    case A.cypher_sort_item{_, d} <> rest a <> ra b <> rb:
      KeyThen(d, a, b, KeysThen(rest, ra, rb))
    case _ _ _:
      Unit

def keys_of(x: GRow) -> List<&2, Maybe<&2, A.CypherValue>>:
  match x:
    case grow{_, ks}:
      ks

def GSorted.go(xs: List<&2, GRow>, +order: List<&2, A.CypherSortItem>, x: GRow) -> Type:
  match xs x:
    case Nil{} _:
      Unit
    case +y <> rest grow{_, ka}:
      KeysThen(order, ka, keys_of(y)) & GSorted.go(rest, order, y)

def GSorted(+order: List<&2, A.CypherSortItem>, xs: List<&2, GRow>) -> Type:
  match xs:
    case Nil{}:
      Unit
    case x <> rest:
      GSorted.go(rest, order, x)

# DISTINCT on grouped rows: as Distinct.go, by the projected row
def GDistinct.go(+cols: List<&2, String>, xs: List<&2, GRow>, +kept: List<&2, Projected>, out: List<&2, GRow>) -> Type:
  match xs out:
    case Nil{} Nil{}:
      Unit
    case Nil{} _ <> _:
      Empty
    case +x <> rest Nil{}:
      {seen(cols, row_of(gx(x)), kept) == True{} : Bool} & GDistinct.go(cols, rest, kept, Nil{})
    case +x <> rest +y <> +more:
      Either<&1, &1, {x == y : GRow} & {seen(cols, row_of(gx(x)), kept) == False{} : Bool} & GDistinct.go(cols, rest, gx(x) <> kept, more), {seen(cols, row_of(gx(x)), kept) == True{} : Bool} & GDistinct.go(cols, rest, kept, y <> more)>

def GDistinct(distinct: Bool, +cols: List<&2, String>, +xs: List<&2, GRow>, +out: List<&2, GRow>) -> Type:
  match distinct:
    case False{}:
      {out == xs : List<&2, GRow>}
    case True{}:
      GDistinct.go(cols, xs, Nil{}, out)

# --- Where a grouped projection stops: a key or an aggregation's argument
# fails in an incoming row; SKIP or LIMIT is no count; or an item or sort key
# fails on a group, an aggregation of sum or avg is not of numbers (TypeError),
# or WHERE fails on a grouped row

def CallFails(c: A.CypherExpr, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +k: String) -> Type:
  match c:
    case A.expr_function{_, args, _}:
      Fails(said(arg_of(args), db, u, p), k)
    case _:
      Empty

def CallsFail(calls: List<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +k: String) -> Type:
  match calls:
    case Nil{}:
      Empty
    case c <> rest:
      Either<&1, &1, CallFails(c, db, p, u, k), CallsFail(rest, db, p, u, k)>

def RowFails(items: List<&2, A.CypherReturnItem>, +order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +k: String) -> Type:
  match items:
    case Nil{}:
      Empty
    case A.cypher_return_item{+e, _, _} <> rest:
      Either<&1, &1, Bool.pick(Type, holds_agg(Some{e}), CallsFail(aggs_in(Some{e}), db, p, u, k), Fails(said(e, db, u, p), k)), RowFails(rest, order, db, p, u, k)>

def OnGroupFails(+e: A.CypherExpr, +db: R.CypherDatabase, +p: S.Row(), +g: Rows(), +h: S.Row(), +k: String) -> Type:
  Either<&1, &1, OnGroup(e, db, p, g, h, o => Fails(o, k)), {k == "TypeError" : String} & Sigma<&1, &1, A.CypherExpr, +c => S.In(A.CypherExpr, c, aggs_in(Some{e})) & Sigma<&1, &1, List<&2, A.CypherValue>, +cs => Cands(arg_of(args_of(Some{c})), db, p, g, cs) & {Bool.or(all_numbers(non_null(cs)), all_durations(non_null(cs))) == False{} : Bool}>>>

def GroupFails(items: List<&2, A.CypherReturnItem>, order: List<&2, A.CypherSortItem>, +db: R.CypherDatabase, +p: S.Row(), +g: Rows(), +k: String) -> Type:
  match items order:
    case A.cypher_return_item{e, _, _} <> rest _:
      Either<&1, &1, OnGroupFails(e, db, p, g, head_row(g), k), GroupFails(rest, order, db, p, g, k)>
    case Nil{} A.cypher_sort_item{e, _} <> rest:
      Either<&1, &1, OnGroupFails(e, db, p, g, head_row(g), k), GroupFails(Nil{}, rest, db, p, g, k)>
    case Nil{} Nil{}:
      Empty

def gpage(skip: Maybe<&2, Nat>, limit: Maybe<&2, Nat>, xs: List<&2, GRow>) -> List<&2, GRow>:
  match skip limit:
    case None{} None{}:
      xs
    case Some{s} None{}:
      List.drop(&2, GRow, xs, s)
    case None{} Some{l}:
      List.take(&2, GRow, xs, l)
    case Some{s} Some{l}:
      List.take(&2, GRow, List.drop(&2, GRow, xs, s), l)

def Grouped(+distinct: Bool, +items: List<&2, A.CypherReturnItem>, +where_expr: Maybe<&2, A.CypherExpr>, +order: List<&2, A.CypherSortItem>, +skip: Maybe<&2, A.CypherExpr>, +limit: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows(), out: PStep) -> Type:
  match out:
    case done{cols, rows1}:
      {cols == PRJ.projection_columns(items) : List<&2, String>}
        & Sigma<&1, &1, List<&2, Rows()>, +gs => Groups(key_items(items), db, p, rows, gs)
        & Sigma<&1, &1, List<&2, GRow>, +b => GBuilt(items, order, db, p, gs, b)
        & Sigma<&1, &1, List<&2, GRow>, +d => GDistinct(distinct, PRJ.projection_columns(items), b, d)
        & Sigma<&1, &1, List<&2, GRow>, +o => Perm<GRow, d, o> & GSorted(order, o)
        & Sigma<&1, &1, Maybe<&2, Nat>, +sk => Count(db, p, skip, sk)
        & Sigma<&1, &1, Maybe<&2, Nat>, +li => Count(db, p, limit, li)
        & Sigma<&1, &1, List<&2, Projected>, +f => FilterP(where_expr, db, p, gxs(gpage(sk, li, o)), f) & {rows1 == rows_only(f) : Rows()}>>>>>>>
    case halts{c}:
      Either<&1, &1, Sigma<&1, &1, S.Row(), +u => S.In(S.Row(), u, rows) & RowFails(items, order, db, p, u, c)>,
        Either<&1, &1, Either<&1, &1, CountFails(db, p, skip, c), CountFails(db, p, limit, c)>,
          Sigma<&1, &1, List<&2, Rows()>, +gs => Groups(key_items(items), db, p, rows, gs) & Either<&1, &1,
            Sigma<&1, &1, Rows(), +g => S.In(Rows(), g, gs) & GroupFails(items, order, db, p, g, c)>,
            Sigma<&1, &1, List<&2, GRow>, +b => GBuilt(items, order, db, p, gs, b) & Sigma<&1, &1, GRow, +x => S.In(GRow, x, b) & WhereFails(where_expr, db, p, env_of(gx(x)), c)>>>>>>

def Projection.go(aggregates: Bool, +distinct: Bool, +items: List<&2, A.CypherReturnItem>, +where_expr: Maybe<&2, A.CypherExpr>, +order: List<&2, A.CypherSortItem>, +skip: Maybe<&2, A.CypherExpr>, +limit: Maybe<&2, A.CypherExpr>, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows(), out: PStep) -> Type:
  match aggregates:
    case False{}:
      Plain(distinct, items, where_expr, order, skip, limit, db, p, rows, out)
    case True{}:
      Grouped(distinct, items, where_expr, order, skip, limit, db, p, rows, out)

# `*`: an item x for each variable x in scope, in some order, then the others
def star_items(names: List<&2, String>) -> List<&2, A.CypherReturnItem>:
  match names:
    case Nil{}:
      Nil{}
    case +n <> rest:
      A.cypher_return_item{A.expr_variable{n}, None{}, n} <> star_items(rest)

def no_star(items: List<&2, A.CypherReturnItem>) -> List<&2, A.CypherReturnItem>:
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_return_item{A.expr_star{}, _, _} <> rest:
      no_star(rest)
    case item <> rest:
      item <> no_star(rest)

def Expanded.go(star: Bool, +items: List<&2, A.CypherReturnItem>, +scope: List<&2, String>, +items2: List<&2, A.CypherReturnItem>) -> Type:
  match star:
    case False{}:
      {items2 == items : List<&2, A.CypherReturnItem>}
    case True{}:
      Sigma<&1, &1, List<&2, String>, +ns => Perm<String, scope, ns> & {items2 == List.append(&2, A.CypherReturnItem, star_items(ns), no_star(items)) : List<&2, A.CypherReturnItem>}>

def Projection(pr: A.CypherProjection, +scope: List<&2, String>, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows(), +out: PStep) -> Type:
  match pr:
    case A.cypher_projection{+distinct, +items, +where_expr, +order, +skip, +limit}:
      Sigma<&1, &1, List<&2, A.CypherReturnItem>, +items2 => Expanded.go(PRJ.projection_has_star(items), items, scope, items2)
        & Projection.go(Bool.or(PRJ.projection_items_have_aggregate(items2), PRJ.projection_order_has_aggregate(order)), distinct, items2, where_expr, order, skip, limit, db, p, rows, out)>

def step_of(+db: R.CypherDatabase, o: PStep) -> Step:
  match o:
    case done{_, rows}:
      goes{db, rows}
    case halts{c}:
      stops{c}

def WithClause(pr: A.CypherProjection, +scope: List<&2, String>, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows(), +out: Step) -> Type:
  Sigma<&1, &1, PStep, +o => Projection(pr, scope, db, p, rows, o) & {out == step_of(db, o) : Step}>

# --- CALL, subqueries, updates (not written yet) -------------------------------------

# CALL proc(...) YIELD ..., and CALL { subquery }
def CallClause(c: A.CypherReadingClause, db: R.CypherDatabase, p: S.Row(), procedures: List<&2, PR.CypherProcedure>, rows: List<&2, S.Row()>, out: Step) -> Type:
  ?TODO

# CREATE, MERGE, SET, REMOVE, DELETE, FOREACH: the graph after, and the rows
def UpdateClause(c: A.CypherUpdatingClause, db: R.CypherDatabase, p: S.Row(), rows: List<&2, S.Row()>, out: Step) -> Type:
  ?TODO

# --- Clauses -------------------------------------------------------------------------

def ReadingClause(c: A.CypherReadingClause, +scope: List<&2, String>, +db: R.CypherDatabase, +p: S.Row(), +procedures: List<&2, PR.CypherProcedure>, +rows: List<&2, S.Row()>, +out: Step) -> Type:
  match c:
    case A.clause_match{optional, pattern, where_expr}:
      MatchClause(pattern, where_expr, optional, False{}, db, p, rows, out)
    case A.clause_mandatory_match{pattern, where_expr}:
      MatchClause(pattern, where_expr, False{}, True{}, db, p, rows, out)
    case A.clause_unwind{e, x}:
      UnwindClause(e, x, db, p, rows, out)
    case A.clause_with{pr}:
      WithClause(pr, scope, db, p, rows, out)
    case A.clause_call{call}:
      CallClause(A.clause_call{call}, db, p, procedures, rows, out)
    case A.clause_subquery{tokens}:
      CallClause(A.clause_subquery{tokens}, db, p, procedures, rows, out)

def Clause(c: A.CypherQueryClause, +scope: List<&2, String>, +db: R.CypherDatabase, +p: S.Row(), +procedures: List<&2, PR.CypherProcedure>, +rows: List<&2, S.Row()>, +out: Step) -> Type:
  match c:
    case A.clause_reading{rc}:
      ReadingClause(rc, scope, db, p, procedures, rows, out)
    case A.clause_updating{uc}:
      UpdateClause(uc, db, p, rows, out)

# the variables in scope after a clause: a WITH's columns, else those before
# and the ones the clause binds (openCypher 9, "WITH": it "separates" scopes)
def scope_after(+c: A.CypherQueryClause, +scope: List<&2, String>) -> List<&2, String>:
  Bool.pick(List<&2, String>, QE.clause_is_with(c), QE.clause_scope_names(c), QE.scope_add_all(QE.clause_scope_names(c), scope))

# clauses in order: each takes what the one before handed on; an error stops
# the query ([[C Q]](T) = [[Q]]([[C]](T)), Francis et al. 6.2)
type Clauses<-cs: List<&2, A.CypherQueryClause>, -scope: List<&2, String>, -db: R.CypherDatabase, -p: S.Row(), -procedures: List<&2, PR.CypherProcedure>, -rows: List<&2, S.Row()>, -out: Step> is Type:
  NoMore{hc: {cs == [] : List<&2, A.CypherQueryClause>}, ho: {out == goes{db, rows} : Step}}
  StopsAt{c: A.CypherQueryClause, more: List<&2, A.CypherQueryClause>, hc: {cs == c <> more : List<&2, A.CypherQueryClause>}, category: String, h: Clause(c, scope, db, p, procedures, rows, stops{category}), ho: {out == stops{category} : Step}}
  GoesOn{c: A.CypherQueryClause, more: List<&2, A.CypherQueryClause>, hc: {cs == c <> more : List<&2, A.CypherQueryClause>}, db1: R.CypherDatabase, rows1: List<&2, S.Row()>, h: Clause(c, scope, db, p, procedures, rows, goes{db1, rows1}), k: Clauses<more, scope_after(c, scope), db1, p, procedures, rows1, out>}

# --- Queries -----------------------------------------------------------------------

# the table of a projection's rows: each row's values, in the columns' order
def RowValues(cols: List<&2, String>, +r: S.Row(), vs: List<&2, A.CypherValue>) -> Type:
  match cols vs:
    case Nil{} Nil{}:
      Unit
    case c <> cs v <> more:
      {F.record_get(c, r) == Some{v} : Maybe<&2, A.CypherValue>} & RowValues(cs, r, more)
    case _ _:
      Empty

def Values(+cols: List<&2, String>, rows: Rows(), vs: List<&2, List<&2, A.CypherValue>>) -> Type:
  match rows vs:
    case Nil{} Nil{}:
      Unit
    case r <> rest v <> more:
      RowValues(cols, r, v) & Values(cols, rest, more)
    case _ _:
      Empty

def Answers(+db: R.CypherDatabase, o: PStep, +a: Answer) -> Type:
  match o:
    case done{+cols, rows}:
      Sigma<&1, &1, List<&2, List<&2, A.CypherValue>>, +vs => Values(cols, rows, vs) & {a == answered{db, table{cols, vs}} : Answer}>
    case halts{c}:
      {a == failed{c} : Answer}

def Returned.go(pr: Maybe<&2, A.CypherProjection>, +scope: List<&2, String>, +db: R.CypherDatabase, +p: S.Row(), +rows: Rows(), +a: Answer) -> Type:
  match pr:
    case None{}:
      {a == answered{db, table{Nil{}, Nil{}}} : Answer}
    case Some{x}:
      Sigma<&1, &1, PStep, +o => Projection(x, scope, db, p, rows, o) & Answers(db, o, a)>

# a single query's RETURN, on what its clauses handed on (a query without
# RETURN, ending in an update, gives no columns and no rows). pr is the
# RETURN, or for a query that is one CALL, the columns it yields
# (QE.query_projection, a rewrite: openCypher 9, "standalone CALL")
def Returned(pr: Maybe<&2, A.CypherProjection>, +scope: List<&2, String>, s: Step, +p: S.Row(), +a: Answer) -> Type:
  match s:
    case stops{c}:
      {a == failed{c} : Answer}
    case goes{db, rows}:
      Returned.go(pr, scope, db, p, rows, a)

def SingleMeans(+cs: List<&2, A.CypherQueryClause>, pr: Maybe<&2, A.CypherProjection>, +db: R.CypherDatabase, +p: S.Row(), +procedures: List<&2, PR.CypherProcedure>, +a: Answer) -> Type:
  Sigma<&1, &1, Step, +s => Clauses<cs, Nil{}, db, p, procedures, [[]], s> & Returned(QE.query_projection(pr, cs, procedures), QE.query_scope_names(cs), s, p, a)>

def BranchMeans(q: A.CypherQuery, +db: R.CypherDatabase, +p: S.Row(), +procedures: List<&2, PR.CypherProcedure>, +a: Answer) -> Type:
  match q:
    case A.query_single{cs, pr}:
      SingleMeans(cs, pr, db, p, procedures, a)
    case A.query_union{_, _}:
      Empty

def db_after(a: Answer, db: R.CypherDatabase) -> R.CypherDatabase:
  match a:
    case answered{db1, _}:
      db1
    case _:
      db

# after a branch that fails, none runs
def Then(a: Answer, k: Type, more: List<&2, Answer>) -> Type:
  match a:
    case answered{_, _}:
      k
    case _:
      {more == [] : List<&2, Answer>}

# UNION's branches run in turn, each on the graph the one before left
def Branches(bs: List<&2, A.CypherQuery>, +db: R.CypherDatabase, +p: S.Row(), +procedures: List<&2, PR.CypherProcedure>, answers: List<&2, Answer>) -> Type:
  match bs answers:
    case Nil{} Nil{}:
      Unit
    case b <> rest +a <> +more:
      BranchMeans(b, db, p, procedures, a) & Then(a, Branches(rest, db_after(a, db), p, procedures, more), more)
    case _ _:
      Empty

# a row of a later branch, by the first branch's columns (UNION matches
# columns by name: Union1-3)
def col_value(+c: String, cols: List<&2, String>, vs: List<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match cols vs:
    case k <> ks v <> more:
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(c, k), Some{v}, col_value(c, ks, more))
    case _ _:
      None{}

def AlignRow(cols: List<&2, String>, +bcols: List<&2, String>, +vs: List<&2, A.CypherValue>, ws: List<&2, A.CypherValue>) -> Type:
  match cols ws:
    case Nil{} Nil{}:
      Unit
    case c <> cs w <> more:
      {col_value(c, bcols, vs) == Some{w} : Maybe<&2, A.CypherValue>} & AlignRow(cs, bcols, vs, more)
    case _ _:
      Empty

def AlignRows(+cols: List<&2, String>, +bcols: List<&2, String>, rows: List<&2, List<&2, A.CypherValue>>, ws: List<&2, List<&2, A.CypherValue>>) -> Type:
  match rows ws:
    case Nil{} Nil{}:
      Unit
    case v <> rest w <> more:
      AlignRow(cols, bcols, v, w) & AlignRows(cols, bcols, rest, more)
    case _ _:
      Empty

def values_equiv(xs: List<&2, A.CypherValue>, ys: List<&2, A.CypherValue>) -> Bool:
  match xs ys:
    case Nil{} Nil{}:
      True{}
    case x <> xr y <> yr:
      Bool.and(equiv(x, y), values_equiv(xr, yr))
    case _ _:
      False{}

def values_seen(+v: List<&2, A.CypherValue>, xs: List<&2, List<&2, A.CypherValue>>) -> Bool:
  match xs:
    case Nil{}:
      False{}
    case x <> rest:
      Bool.or(values_equiv(v, x), values_seen(v, rest))

# UNION without ALL: one row of each class of equivalent rows
def Dedup.go(xs: List<&2, List<&2, A.CypherValue>>, +kept: List<&2, List<&2, A.CypherValue>>, out: List<&2, List<&2, A.CypherValue>>) -> Type:
  match xs out:
    case Nil{} Nil{}:
      Unit
    case Nil{} _ <> _:
      Empty
    case +x <> rest Nil{}:
      {values_seen(x, kept) == True{} : Bool} & Dedup.go(rest, kept, Nil{})
    case +x <> rest +y <> +more:
      Either<&1, &1, {x == y : List<&2, A.CypherValue>} & {values_seen(x, kept) == False{} : Bool} & Dedup.go(rest, x <> kept, more), {values_seen(x, kept) == True{} : Bool} & Dedup.go(rest, kept, y <> more)>

def Dedup(all: Bool, +xs: List<&2, List<&2, A.CypherValue>>, +out: List<&2, List<&2, A.CypherValue>>) -> Type:
  match all:
    case True{}:
      {out == xs : List<&2, List<&2, A.CypherValue>>}
    case False{}:
      Dedup.go(xs, Nil{}, out)

def first_cols(cols: Maybe<&2, List<&2, String>>, bcols: List<&2, String>) -> List<&2, String>:
  match cols:
    case None{}:
      bcols
    case Some{cs}:
      cs

def Unioned.end(+all: Bool, cols: Maybe<&2, List<&2, String>>, +db: R.CypherDatabase, +acc: List<&2, List<&2, A.CypherValue>>, +a: Answer) -> Type:
  match cols:
    case None{}:
      Empty
    case Some{+cs}:
      Sigma<&1, &1, List<&2, List<&2, A.CypherValue>>, +d => Dedup(all, acc, d) & Sigma<&1, &1, List<&2, List<&2, A.CypherValue>>, +o => Perm<List<&2, A.CypherValue>, d, o> & {a == answered{db, table{cs, o}} : Answer}>>

# the branches' rows, one after the other (UNION ALL) or less the rows
# equivalent to one before (UNION), Francis et al. 6.2; an error of a branch
# is the query's
def Unioned(+all: Bool, answers: List<&2, Answer>, +cols: Maybe<&2, List<&2, String>>, +db: R.CypherDatabase, +acc: List<&2, List<&2, A.CypherValue>>, +a: Answer) -> Type:
  match answers:
    case Nil{}:
      Unioned.end(all, cols, db, acc, a)
    case failed{c} <> _:
      {a == failed{c} : Answer}
    case refused{_} <> _:
      Empty
    case answered{db1, table{+bcols, rows}} <> rest:
      Sigma<&1, &1, List<&2, List<&2, A.CypherValue>>, +ws => AlignRows(first_cols(cols, bcols), bcols, rows, ws) & Unioned(all, rest, Some{first_cols(cols, bcols)}, db1, List.append(&2, List<&2, A.CypherValue>, acc, ws), a)>

def Union(branches: List<&2, A.CypherQuery>, +all: Bool, +db: R.CypherDatabase, +p: S.Row(), +procedures: List<&2, PR.CypherProcedure>, +a: Answer) -> Type:
  Sigma<&1, &1, List<&2, Answer>, +answers => Branches(branches, db, p, procedures, answers) & Unioned(all, answers, None{}, db, Nil{}, a)>

def Means(q: A.CypherQuery, +db: R.CypherDatabase, +p: S.Row(), +procedures: List<&2, PR.CypherProcedure>, +a: Answer) -> Type:
  match q:
    case A.query_single{cs, pr}:
      SingleMeans(cs, pr, db, p, procedures, a)
    case A.query_union{branches, all}:
      Union(branches, all, db, p, procedures, a)

# the parameters' names
def names(p: S.Row()) -> List<&2, String>:
  SEM.binding_names(p)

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
