# Which queries are valid before anything runs: the typing rules of
# SpecStatic.bend (expressions) extended to clauses and queries, written as
# on paper. A clause is read in a scope, the names it may use with their
# types, and gives the scope the next clause reads:
#   n; ctx; s |- clause => s'          Rule<clause{n, ctx, s, clause, s'}>
# ctx holds the parameters given, the procedures known, and whether the
# query is a lone CALL (openCypher 9, 4.4: "a so-called standalone procedure
# call"). n bounds how deep CALL { } subqueries nest in the derivation (each
# one lowers it by one): a query is valid when it has a derivation for some n.
#
# Sources: the official TCK's scenarios that "should be raised at compile
# time" (named as Feature [scenario]), the grammar, openCypher 9
# (/Users/.../openCypher9.txt, cited by section), and, for CALL { } which no
# TCK scenario has, Neo4j's documentation. The static check
# (Semantic.check_query) is proved to decide these rules (SpecValidLaws).
#
# The rules read the query's text through a few functions of Semantic.bend
# that say what is written, not what is allowed: the names a pattern
# introduces in order (pattern_binds), its relationships and expressions, a
# projection's column names, which expressions hold an aggregation, the
# grouping keys, an ORDER BY item with projected expressions replaced by their
# columns, and whether an expression is constant. Each is named where used.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Tokens.bend as T
import ./StaticTypes.bend as ST
import ./SpecStatic.bend as S
import ./ProcedureEval.bend as PE
import ./Semantic.bend as SEM

def Scope() -> Data:
  List<&2, ST.SVar>

def Exprs() -> Data:
  List<&2, A.CypherExpr>

# --- What a name already bound may be matched as ----------------------------------

# A name bound to a value of type t may stand for a node in a pattern only if
# t may be a node: not a value (Match1 [11]: true, 123, 'foo', [], {x: 1}; a
# property's value is none either), a list (Match3 [30]), a relationship
# (Match2 [9]) or a path (Match1 [8]).
def holds_node(t: ST.SType) -> Bool:
  match t:
    case ST.st_any{}: True{}
    case ST.st_null{}: True{}
    case ST.st_node{}: True{}
    case _: False{}

# ... for a relationship (Match2 [13], Match1 [7], Match1 [10])
def holds_rel(t: ST.SType) -> Bool:
  match t:
    case ST.st_any{}: True{}
    case ST.st_null{}: True{}
    case ST.st_rel{}: True{}
    case _: False{}

# ... for a variable-length relationship, a list of relationships: a list
# whose elements may be relationships (Match1 [9]: a node cannot)
def holds_rels(t: ST.SType) -> Bool:
  match t:
    case ST.st_any{}: True{}
    case ST.st_null{}: True{}
    case ST.st_list{e}: holds_rel(e)
    case _: False{}

def is_in(+x: String, names: List<&2, String>) -> Bool:
  match names:
    case Nil{}:
      False{}
    case y <> rest:
      Bool.or(String.eq(y, x), is_in(x, rest))

# --- Relationships an update creates ---------------------------------------------

def has_one_type(kinds: List<&2, String>) -> Bool:
  match kinds:
    case [_]: True{}
    case _: False{}

def has_direction(d: A.CypherDirection) -> Bool:
  match d:
    case A.direction_left{}: True{}
    case A.direction_right{}: True{}
    case _: False{}

def has_length(r: A.CypherRange) -> Bool:
  match r:
    case A.range_none{}: False{}
    case _: True{}

# every relationship CREATE (directed) or MERGE makes has one type
# (Create2 [18, 21], Merge5 [23-25]), a direction where CREATE makes it
# (Create2 [19, 20]; MERGE may match either way), and no length
# (Create2 [22], Merge5 [28])
def creatable(+directed: Bool, rels: List<&2, A.CypherRelationshipPattern>) -> Bool:
  match rels:
    case Nil{}:
      True{}
    case A.cypher_relationship_pattern{d, _, kinds, range, _, _} <> rest:
      Bool.and(has_one_type(kinds), Bool.and(Bool.or(Bool.not(directed), has_direction(d)), Bool.and(Bool.not(has_length(range)), creatable(directed, rest))))

# DELETE takes nodes, relationships, paths (and lists of them, or null): a
# Boolean, number, string or map is refused (Delete5 [9])
def deletable(t: ST.SType) -> Bool:
  match t:
    case ST.st_bool{}: False{}
    case ST.st_int{}: False{}
    case ST.st_float{}: False{}
    case ST.st_string{}: False{}
    case ST.st_map{}: False{}
    case _: True{}

# an optional WHERE: its condition is a truth, where no aggregation may stand
# (MatchWhere1 [15])
def Where(-s: Scope(), m: Maybe<&2, A.CypherExpr>) -> Data:
  match m:
    case None{}:
      Unit
    case Some{e}:
      S.IsTest(s, ST.sagg_forbidden{}, e)

# the updates of a FOREACH, as clauses
def updates(us: List<&2, A.CypherUpdatingClause>) -> List<&2, A.CypherQueryClause>:
  match us:
    case Nil{}:
      Nil{}
    case u <> rest:
      A.clause_updating{u} <> updates(rest)

# --- Projections ---------------------------------------------------------------------

def is_star(item: A.CypherReturnItem) -> Bool:
  match item:
    case A.cypher_return_item{A.expr_star{}, _, _}: True{}
    case _: False{}

# the scope after WITH or RETURN: its columns, and with * the names before
# that no column hides
def after(star: Bool, +s: Scope(), +cols: Scope()) -> Scope():
  List.append(&2, ST.SVar, cols, Bool.pick(Scope(), star, SEM.scope_without(SEM.scope_names(cols), s), Nil{}))

# what ORDER BY and WITH's WHERE see: the columns, and the names before too
# unless the projection aggregates or is DISTINCT (ReturnOrderBy2 [13]),
# with an expression that is projected read as its column
def visible(aggregating: Bool, distinct: Bool, +post: Scope(), +s: Scope()) -> Scope():
  Bool.pick(Scope(), Bool.or(aggregating, distinct), post, List.append(&2, ST.SVar, post, s))

# RETURN * where no name is bound (Return7 [2])
def star_of_nothing(is_with: Bool, items: List<&2, A.CypherReturnItem>, s: Scope()) -> Bool:
  Bool.and(Bool.and(SEM.items_have_star(items), Bool.not(is_with)), List.is_empty(&2, ST.SVar, s))

# an aggregating projection whose aggregating items use a name outside an
# aggregation that is not a grouping key (Return6 [20, 21], With6 [8, 9])
def ambiguous(aggregating: Bool, +items: List<&2, A.CypherReturnItem>) -> Bool:
  Bool.and(aggregating, Bool.not(SEM.items_grouping_ok(SEM.grouping_keys(items), items)))

# WITH needs every item that is not a name to be aliased (With4 [5])
def unaliased(is_with: Bool, items: List<&2, A.CypherReturnItem>) -> Bool:
  Bool.and(is_with, SEM.items_unaliased(items))

# two columns with one name (Return4 [10], With4 [4])
def duplicate_columns(items: List<&2, A.CypherReturnItem>) -> Bool:
  SEM.names_have_duplicate(SEM.item_explicit_names(items))

def agg_flag(aggregating: Bool) -> ST.SAgg:
  match aggregating:
    case True{}: ST.sagg_allowed{}
    case False{}: ST.sagg_forbidden{}

# an aggregation in ORDER BY of a projection that does not aggregate
# (ReturnOrderBy2 [14], WithOrderBy2 [25])
def misplaced_aggregation(aggregating: Bool, e: A.CypherExpr) -> Bool:
  Bool.and(Bool.not(aggregating), SEM.expr_has_aggregate(e))

# ORDER BY of an aggregating projection groups by the keys and the columns
# (ReturnOrderBy6 [5], WithOrderBy4 [20])
def groups(aggregating: Bool, keys: List<&2, String>, e: A.CypherExpr) -> Bool:
  Bool.or(Bool.not(aggregating), SEM.grouping_ok(keys, e))

def where_of(+pairs: List<&2, SEM.SPair>, m: Maybe<&2, A.CypherExpr>) -> Maybe<&2, A.CypherExpr>:
  match m:
    case None{}:
      None{}
    case Some{e}:
      Some{SEM.rewrite_projected(e, pairs, True{})}

# SKIP and LIMIT: a constant (ReturnSkipLimit1 [5, 10], 2 [9]) that is no
# negative integer (ReturnSkipLimit1 [7, 11], 2 [12, 13]) and no float
# (ReturnSkipLimit1 [9], 2 [16, 17]) where it is written as a literal
def is_ok(r: R.CypherEval<ST.SType>) -> Bool:
  match r:
    case R.eval_ok{_}: True{}
    case R.eval_error{_}: False{}

def count_ok(m: Maybe<&2, A.CypherExpr>) -> Bool:
  is_ok(SEM.count_expr_check(m))

# --- Procedure calls --------------------------------------------------------------------

# the procedure's inputs, their declared types and its outputs
def inputs(p: PE.CypherProcedure) -> List<&2, String>:
  SEM.proc_inputs(p)

def input_types(p: PE.CypherProcedure) -> List<&2, String>:
  SEM.proc_input_types(p)

def outputs(p: PE.CypherProcedure) -> List<&2, String>:
  SEM.proc_outputs(p)

# arguments passed as `CALL p` with no parentheses: implicitly, from the
# parameters of the same names
def implicit(args: Exprs()) -> Bool:
  SEM.args_implicit(args)

def yields_all(yields: List<&2, A.CypherYieldItem>) -> Bool:
  SEM.yields_star(yields)

# the names a call binds: what it yields, renamed; with YIELD * every output
def yielded(+yields: List<&2, A.CypherYieldItem>, p: PE.CypherProcedure) -> List<&2, String>:
  Bool.pick(List<&2, String>, yields_all(yields), outputs(p), A.yield_columns(yields))

# a name in both: a call may not rebind a name (openCypher 9, 4.4: "a
# procedure call cannot shadow a variable that was previously bound";
# Call1 [15], Call5 [5, 6])
def rebinds(+names: List<&2, String>, +s: Scope()) -> Bool:
  Bool.or(SEM.names_have_duplicate(names), SEM.names_any_in(names, s))

# --- CALL { } subqueries -----------------------------------------------------------------

# a subquery's branches
def branches_of(q: A.CypherQuery) -> List<&2, A.CypherQuery>:
  match q:
    case A.query_single{cs, pr}:
      [A.query_single{cs, pr}]
    case A.query_union{qs, _}:
      qs

# a branch that starts with WITH imports the outer names; any other starts
# from none (Neo4j: "importing WITH")
def start(cs: List<&2, A.CypherQueryClause>, +outer: Scope()) -> Scope():
  Bool.pick(Scope(), A.clauses_lead_with_with(cs), outer, Nil{})

# the subquery's columns are its first branch's
def keep(first: Maybe<&2, Maybe<&2, Scope()>>, +post: Maybe<&2, Scope()>) -> Maybe<&2, Maybe<&2, Scope()>>:
  match first:
    case None{}:
      Some{post}
    case Some{f}:
      Some{f}

# two branches' columns agree (Union1 [5], Union2 [5])
def same_columns(+a: Maybe<&2, Scope()>, +b: Maybe<&2, Scope()>) -> Bool:
  match a b:
    case Some{x} Some{y}:
      SEM.strings_eq(SEM.scope_names(x), SEM.scope_names(y))
    case _ _:
      True{}

def agrees(first: Maybe<&2, Maybe<&2, Scope()>>, +post: Maybe<&2, Scope()>) -> Bool:
  match first:
    case None{}:
      True{}
    case Some{f}:
      same_columns(f, post)

# --- Queries --------------------------------------------------------------------------------

def columns_of(star: Bool, +post: Scope()) -> Maybe<&2, List<&2, String>>:
  Bool.pick(Maybe<&2, List<&2, String>>, star, None{}, Some{SEM.scope_names(post)})

# --- The judgments and their rules -------------------------------------------------------------

type Judgment is Data:
  # s; mode; local |- names => s': the names a pattern introduces, in order
  # (local: the relationships named so far in it)
  binds{s: List<&2, ST.SVar>, mode: SEM.SMode, items: List<&2, SEM.SBind>, local: List<&2, String>, out: List<&2, ST.SVar>}
  # every expression is one DELETE takes
  deletes{s: List<&2, ST.SVar>, es: List<&2, A.CypherExpr>}
  # the items of WITH or RETURN, with their columns
  columns{s: List<&2, ST.SVar>, items: List<&2, A.CypherReturnItem>, cols: List<&2, ST.SVar>}
  # the ORDER BY items
  orders{s: List<&2, ST.SVar>, pairs: List<&2, SEM.SPair>, keys: List<&2, String>, aggregating: Bool, es: List<&2, A.CypherExpr>}
  # s |- WITH / RETURN pr => s'
  projection{s: List<&2, ST.SVar>, pr: A.CypherProjection, is_with: Bool, out: List<&2, ST.SVar>}
  # a call's explicit arguments, against the declared types
  args{s: List<&2, ST.SVar>, es: List<&2, A.CypherExpr>, types: List<&2, String>}
  # a call's arguments, explicit or implicit
  arguments{params: List<&2, String>, s: List<&2, ST.SVar>, inputs: List<&2, String>, types: List<&2, String>, es: List<&2, A.CypherExpr>}
  # n; ctx; s |- clause => s'
  clause{n: Nat, ctx: SEM.SCtx, s: List<&2, ST.SVar>, c: A.CypherQueryClause, out: List<&2, ST.SVar>}
  clauses{n: Nat, ctx: SEM.SCtx, s: List<&2, ST.SVar>, cs: List<&2, A.CypherQueryClause>, out: List<&2, ST.SVar>}
  # a subquery's branch from the outer scope: what its RETURN makes, if any
  branch{n: Nat, ctx: SEM.SCtx, outer: List<&2, ST.SVar>, q: A.CypherQuery, post: Maybe<&2, List<&2, ST.SVar>>}
  # the branches left, the first one's post, and the outer scope after
  branches{n: Nat, ctx: SEM.SCtx, outer: List<&2, ST.SVar>, qs: List<&2, A.CypherQuery>, first: Maybe<&2, Maybe<&2, List<&2, ST.SVar>>>, out: List<&2, ST.SVar>}
  # a query's columns (None: RETURN *, or none)
  single{n: Nat, ctx: SEM.SCtx, cs: List<&2, A.CypherQueryClause>, pr: Maybe<&2, A.CypherProjection>, cols: Maybe<&2, List<&2, String>>}
  # the branches of a UNION left, after one with columns prev
  union{n: Nat, ctx: SEM.SCtx, qs: List<&2, A.CypherQuery>, prev: Maybe<&2, List<&2, String>>}
  query{n: Nat, ctx: SEM.SCtx, q: A.CypherQuery}

# Rule<j>: the judgment j follows from the rules (as SpecStatic.Valid: the
# Rule fields are premises, h* side conditions, `of` the conclusion).
type Rule<-j: Judgment> is Data:
  # --- the names of a pattern ---
  BindEnd{
    -s: Scope(), -m: SEM.SMode, -l: List<&2, String>,
    of: {j == binds{s, m, Nil{}, l, s} : Judgment},
  }
  # a name not bound yet: bound now (to a node, a relationship, or the list
  # of them where it has a length, a path)
  NodeNew{
    -s: Scope(), -m: SEM.SMode, -x: String, -d: Bool, -one: Bool, -rest: List<&2, SEM.SBind>, -l: List<&2, String>, -out: Scope(),
    h: {ST.scope_get(x, s) == None{} : Maybe<&2, ST.SType>},
    e: Rule<binds{ST.svar{x, ST.st_node{}} <> s, m, rest, l, out}>,
    of: {j == binds{s, m, SEM.sb_node{x, d, one} <> rest, l, out} : Judgment},
  }
  # MATCH: a node bound before is that node (Match1 [11], Match3 [30])
  NodeMatched{
    -s: Scope(), -x: String, -d: Bool, -one: Bool, -t: ST.SType, -rest: List<&2, SEM.SBind>, -l: List<&2, String>, -out: Scope(),
    h: {ST.scope_get(x, s) == Some{t} : Maybe<&2, ST.SType>},
    hk: {holds_node(t) == True{} : Bool},
    e: Rule<binds{s, SEM.smode_match{}, rest, l, out}>,
    of: {j == binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out} : Judgment},
  }
  # CREATE / MERGE: a node bound before may only be an end of a
  # relationship, with no label or property and not alone in its part
  # (Create1 [13-19], Merge1 [15], Merge5 [22])
  NodeLinked{
    -s: Scope(), -x: String, -d: Bool, -one: Bool, -t: ST.SType, -rest: List<&2, SEM.SBind>, -l: List<&2, String>, -out: Scope(),
    h: {ST.scope_get(x, s) == Some{t} : Maybe<&2, ST.SType>},
    hd: {Bool.or(d, one) == False{} : Bool},
    hk: {holds_node(t) == True{} : Bool},
    e: Rule<binds{s, SEM.smode_create{}, rest, l, out}>,
    of: {j == binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out} : Judgment},
  }
  RelNew{
    -s: Scope(), -m: SEM.SMode, -x: String, -v: Bool, -rest: List<&2, SEM.SBind>, -l: List<&2, String>, -out: Scope(),
    h: {ST.scope_get(x, s) == None{} : Maybe<&2, ST.SType>},
    e: Rule<binds{ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, m, rest, x <> l, out}>,
    of: {j == binds{s, m, SEM.sb_rel{x, v} <> rest, l, out} : Judgment},
  }
  # MATCH: a relationship bound before is that relationship (Match2 [13]),
  # named once in the pattern (Match3 [29])
  RelMatched{
    -s: Scope(), -x: String, -t: ST.SType, -rest: List<&2, SEM.SBind>, -l: List<&2, String>, -out: Scope(),
    h: {ST.scope_get(x, s) == Some{t} : Maybe<&2, ST.SType>},
    hl: {is_in(x, l) == False{} : Bool},
    hk: {holds_rel(t) == True{} : Bool},
    e: Rule<binds{s, SEM.smode_match{}, rest, x <> l, out}>,
    of: {j == binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out} : Judgment},
  }
  # MATCH: a variable-length relationship bound before is a list of them
  RelsMatched{
    -s: Scope(), -x: String, -t: ST.SType, -rest: List<&2, SEM.SBind>, -l: List<&2, String>, -out: Scope(),
    h: {ST.scope_get(x, s) == Some{t} : Maybe<&2, ST.SType>},
    hk: {holds_rels(t) == True{} : Bool},
    e: Rule<binds{s, SEM.smode_match{}, rest, x <> l, out}>,
    of: {j == binds{s, SEM.smode_match{}, SEM.sb_rel{x, True{}} <> rest, l, out} : Judgment},
  }
  # (CREATE / MERGE: no rule for a relationship bound before (Create2 [23],
  # Merge5 [26]); nor anywhere for a path bound before (Match6 [21-25]))
  PathNew{
    -s: Scope(), -m: SEM.SMode, -x: String, -rest: List<&2, SEM.SBind>, -l: List<&2, String>, -out: Scope(),
    h: {ST.scope_get(x, s) == None{} : Maybe<&2, ST.SType>},
    e: Rule<binds{ST.svar{x, ST.st_path{}} <> s, m, rest, l, out}>,
    of: {j == binds{s, m, SEM.sb_path{x} <> rest, l, out} : Judgment},
  }

  # --- DELETE ---
  DeleteEnd{
    -s: Scope(),
    of: {j == deletes{s, Nil{}} : Judgment},
  }
  DeleteOne{
    -s: Scope(), -e: A.CypherExpr, -es: Exprs(), -t: ST.SType,
    e1: S.HasType(s, ST.sagg_forbidden{}, e, t),
    h: {deletable(t) == True{} : Bool},
    e2: Rule<deletes{s, es}>,
    of: {j == deletes{s, e <> es} : Judgment},
  }

  # --- projections ---
  ColumnsEnd{
    -s: Scope(),
    of: {j == columns{s, Nil{}, Nil{}} : Judgment},
  }
  # *: no column of its own
  ColumnStar{
    -s: Scope(), -item: A.CypherReturnItem, -rest: List<&2, A.CypherReturnItem>, -cols: Scope(),
    h: {is_star(item) == True{} : Bool},
    e: Rule<columns{s, rest, cols}>,
    of: {j == columns{s, item <> rest, cols} : Judgment},
  }
  # an item: typed where an aggregation may stand (a pattern is no value:
  # Pattern1 [22, 23]); its column is its alias, else its text
  ColumnOf{
    -s: Scope(), -item: A.CypherReturnItem, -rest: List<&2, A.CypherReturnItem>, -t: ST.SType, -cols: Scope(),
    h: {is_star(item) == False{} : Bool},
    e1: S.HasType(s, ST.sagg_allowed{}, SEM.item_expr(item), t),
    e2: Rule<columns{s, rest, cols}>,
    of: {j == columns{s, item <> rest, ST.svar{SEM.item_column(item), t} <> cols} : Judgment},
  }
  OrdersEnd{
    -s: Scope(), -pairs: List<&2, SEM.SPair>, -keys: List<&2, String>, -g: Bool,
    of: {j == orders{s, pairs, keys, g, Nil{}} : Judgment},
  }
  # an ORDER BY item: a value of the names it sees, an aggregation only if
  # the projection aggregates, then grouped as it is
  OrderOne{
    -s: Scope(), -pairs: List<&2, SEM.SPair>, -keys: List<&2, String>, -g: Bool, -e: A.CypherExpr, -es: Exprs(), -t: ST.SType,
    h1: {misplaced_aggregation(g, e) == False{} : Bool},
    e1: S.HasType(s, agg_flag(g), SEM.rewrite_projected(e, pairs, True{}), t),
    h2: {groups(g, keys, e) == True{} : Bool},
    e2: Rule<orders{s, pairs, keys, g, es}>,
    of: {j == orders{s, pairs, keys, g, e <> es} : Judgment},
  }
  Project{
    -s: Scope(), distinct: Bool, items: List<&2, A.CypherReturnItem>, where_expr: Maybe<&2, A.CypherExpr>, order: List<&2, A.CypherSortItem>, skip: Maybe<&2, A.CypherExpr>, limit: Maybe<&2, A.CypherExpr>, -is_with: Bool, -cols: Scope(),
    h0: {star_of_nothing(is_with, items, s) == False{} : Bool},
    e1: Rule<columns{s, items, cols}>,
    h1: {ambiguous(SEM.items_have_aggregate(items), items) == False{} : Bool},
    e2: Rule<orders{
      visible(SEM.items_have_aggregate(items), distinct, after(SEM.items_have_star(items), s, cols), s),
      SEM.item_pairs(items),
      List.append(&2, String, SEM.grouping_keys(items), SEM.scope_names(after(SEM.items_have_star(items), s, cols))),
      SEM.items_have_aggregate(items),
      SEM.order_exprs(order)
    }>,
    h2: {count_ok(skip) == True{} : Bool},
    h3: {count_ok(limit) == True{} : Bool},
    e3: Where(visible(SEM.items_have_aggregate(items), distinct, after(SEM.items_have_star(items), s, cols), s), where_of(SEM.item_pairs(items), where_expr)),
    h4: {unaliased(is_with, items) == False{} : Bool},
    h5: {duplicate_columns(items) == False{} : Bool},
    of: {j == projection{s, A.cypher_projection{distinct, items, where_expr, order, skip, limit}, is_with, after(SEM.items_have_star(items), s, cols)} : Judgment},
  }

  # --- arguments of a procedure call ---
  ArgsEnd{
    -s: Scope(), -types: List<&2, String>,
    of: {j == args{s, Nil{}, types} : Judgment},
  }
  # an argument is a value; where a type is declared, one it may have
  # (Call2 [5, 6]); no aggregation (Call1 [16])
  ArgUndeclared{
    -s: Scope(), -e: A.CypherExpr, -es: Exprs(), -t: ST.SType,
    e1: S.HasType(s, ST.sagg_forbidden{}, e, t),
    e2: Rule<args{s, es, Nil{}}>,
    of: {j == args{s, e <> es, Nil{}} : Judgment},
  }
  ArgDeclared{
    -s: Scope(), -e: A.CypherExpr, -es: Exprs(), -d: String, -ds: List<&2, String>, -t: ST.SType,
    e1: S.HasType(s, ST.sagg_forbidden{}, e, t),
    h: {SEM.type_accepts(d, t) == True{} : Bool},
    e2: Rule<args{s, es, ds}>,
    of: {j == args{s, e <> es, d <> ds} : Judgment},
  }
  # implicit arguments: every input is a parameter given (Call1 [11])
  Implicit{
    -params: List<&2, String>, -s: Scope(), -ins: List<&2, String>, -types: List<&2, String>, -es: Exprs(),
    hi: {implicit(es) == True{} : Bool},
    h: {SEM.names_missing(ins, params) == False{} : Bool},
    of: {j == arguments{params, s, ins, types, es} : Judgment},
  }
  # explicit: one for each input (Call1 [7-10])
  Explicit{
    -params: List<&2, String>, -s: Scope(), -ins: List<&2, String>, -types: List<&2, String>, -es: Exprs(),
    hi: {implicit(es) == False{} : Bool},
    h: {Nat.is_eq(List.length(&2, A.CypherExpr, es), List.length(&2, String, ins)) == True{} : Bool},
    e: Rule<args{s, es, types}>,
    of: {j == arguments{params, s, ins, types, es} : Judgment},
  }

  # --- clauses ---
  # MATCH, OPTIONAL MATCH: the pattern's own expressions (property maps,
  # inline WHEREs) as exists(pattern) reads them, its names, then WHERE
  Match{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), optional: Bool, p: A.CypherPattern, w: Maybe<&2, A.CypherExpr>, -t: ST.SType, -out: Scope(),
    e1: S.HasType(s, ST.sagg_forbidden{}, A.expr_exists{p}, t),
    e2: Rule<binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}>,
    e3: Where(out, w),
    of: {j == clause{n, ctx, s, A.clause_reading{A.clause_match{optional, p, w}}, out} : Judgment},
  }
  MandatoryMatch{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), p: A.CypherPattern, w: Maybe<&2, A.CypherExpr>, -t: ST.SType, -out: Scope(),
    e1: S.HasType(s, ST.sagg_forbidden{}, A.expr_exists{p}, t),
    e2: Rule<binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}>,
    e3: Where(out, w),
    of: {j == clause{n, ctx, s, A.clause_reading{A.clause_mandatory_match{p, w}}, out} : Judgment},
  }
  # UNWIND e AS x: x is new (as a procedure's outputs: openCypher 9, 4.4) and
  # holds e's elements
  Unwind{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), e: A.CypherExpr, x: String, -t: ST.SType,
    e1: S.HasType(s, ST.sagg_forbidden{}, e, t),
    h: {ST.scope_get(x, s) == None{} : Maybe<&2, ST.SType>},
    of: {j == clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, ST.svar{x, ST.st_elem(t)} <> s} : Judgment},
  }
  With{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), pr: A.CypherProjection, -out: Scope(),
    e: Rule<projection{s, pr, True{}, out}>,
    of: {j == clause{n, ctx, s, A.clause_reading{A.clause_with{pr}}, out} : Judgment},
  }
  # CALL p(args) YIELD ... WHERE ...: inside a query (not standalone) the
  # arguments are explicit (openCypher 9, 4.4; Call2 [4]), not YIELD *
  # (Call5 [7]), and a procedure with outputs yields them (openCypher 9, 4.4:
  # "YIELD may generally not be omitted"; Call1 [12]). The procedure is known
  # (Call1 [13, 14]); its yields are new names (Call1 [15], Call5 [5, 6]).
  CallProc{
    -n: Nat, -params: List<&2, String>, -procs: List<&2, PE.CypherProcedure>, standalone: Bool, -s: Scope(),
    ns: Maybe<&2, String>, name: String, es: Exprs(), yields: List<&2, A.CypherYieldItem>, w: Maybe<&2, A.CypherExpr>, -p: PE.CypherProcedure,
    hm: {Bool.or(standalone, Bool.not(implicit(es))) == True{} : Bool},
    hy: {Bool.or(standalone, Bool.not(yields_all(yields))) == True{} : Bool},
    hf: {PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs) == Some{p} : Maybe<&2, PE.CypherProcedure>},
    ho: {Bool.and(Bool.and(Bool.not(standalone), SEM.yields_none(yields)), Bool.not(SEM.yields_none_outputs(outputs(p)))) == False{} : Bool},
    e1: Rule<arguments{params, s, inputs(p), input_types(p), es}>,
    hb: {rebinds(yielded(yields, p), s) == False{} : Bool},
    e2: Where(SEM.names_svars(yielded(yields, p), s), w),
    of: {j == clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, SEM.names_svars(yielded(yields, p), s)} : Judgment},
  }
  # CALL { q }: the tokens are a query whose branches are valid one level
  # deeper
  Subquery{
    -m: Nat, -ctx: SEM.SCtx, -s: Scope(), tokens: List<&2, T.CypherToken>, -q: A.CypherQuery, -out: Scope(),
    hp: {SEM.sub_parse(tokens) == Some{q} : Maybe<&2, A.CypherQuery>},
    e: Rule<branches{m, ctx, s, branches_of(q), None{}, out}>,
    of: {j == clause{1n+m, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out} : Judgment},
  }
  # CREATE: the pattern's names (new, or a bare end node), its
  # relationships, then its expressions, which may use its names
  # (Create1 [20], Create2 [24])
  Create{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), p: A.CypherPattern, -out: Scope(), -t: ST.SType,
    e1: Rule<binds{s, SEM.smode_create{}, SEM.pattern_binds(p), Nil{}, out}>,
    h: {creatable(True{}, SEM.pattern_rels(p)) == True{} : Bool},
    e2: S.HasType(out, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}, t),
    of: {j == clause{n, ctx, s, A.clause_updating{A.clause_create{p}}, out} : Judgment},
  }
  # MERGE: as CREATE, undirected allowed; then ON CREATE / ON MATCH
  # (Merge2 [6], Merge3 [5])
  Merge{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), p: A.CypherPattern, actions: List<&2, A.CypherMergeAction>, -out: Scope(), -t: ST.SType, -u: ST.SType,
    e1: Rule<binds{s, SEM.smode_create{}, SEM.pattern_binds(p), Nil{}, out}>,
    h: {creatable(False{}, SEM.pattern_rels(p)) == True{} : Bool},
    e2: S.HasType(out, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}, t),
    e3: S.HasType(out, ST.sagg_forbidden{}, A.expr_list{SEM.merge_action_exprs(actions)}, u),
    of: {j == clause{n, ctx, s, A.clause_updating{A.clause_merge{p, actions}}, out} : Judgment},
  }
  # SET, REMOVE: their expressions are values (Set1 [9]; a pattern is none,
  # Pattern1 [24])
  Set{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), items: List<&2, A.CypherSetItem>, -t: ST.SType,
    e: S.HasType(s, ST.sagg_forbidden{}, A.expr_list{SEM.set_item_exprs(items)}, t),
    of: {j == clause{n, ctx, s, A.clause_updating{A.clause_set{items}}, s} : Judgment},
  }
  Remove{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), items: List<&2, A.CypherRemoveItem>, -t: ST.SType,
    e: S.HasType(s, ST.sagg_forbidden{}, A.expr_list{SEM.remove_item_exprs(items)}, t),
    of: {j == clause{n, ctx, s, A.clause_updating{A.clause_remove{items}}, s} : Judgment},
  }
  # DELETE (Delete5 [8, 9])
  Delete{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), detach: Bool, es: Exprs(),
    e: Rule<deletes{s, es}>,
    of: {j == clause{n, ctx, s, A.clause_updating{A.clause_delete{detach, es}}, s} : Judgment},
  }
  # FOREACH (x IN e | updates): the updates see x, the clauses after do not
  Foreach{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), x: String, e: A.CypherExpr, us: List<&2, A.CypherUpdatingClause>, -t: ST.SType, -inner: Scope(),
    e1: S.HasType(s, ST.sagg_forbidden{}, e, t),
    e2: Rule<clauses{n, ctx, ST.svar{x, ST.st_elem(t)} <> s, updates(us), inner}>,
    of: {j == clause{n, ctx, s, A.clause_updating{A.clause_foreach{x, e, us}}, s} : Judgment},
  }
  ClausesEnd{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(),
    of: {j == clauses{n, ctx, s, Nil{}, s} : Judgment},
  }
  ClausesMore{
    -n: Nat, -ctx: SEM.SCtx, -s: Scope(), -c: A.CypherQueryClause, -cs: List<&2, A.CypherQueryClause>, -s1: Scope(), -out: Scope(),
    e1: Rule<clause{n, ctx, s, c, s1}>,
    e2: Rule<clauses{n, ctx, s1, cs, out}>,
    of: {j == clauses{n, ctx, s, c <> cs, out} : Judgment},
  }

  # --- subqueries ---
  BranchUnit{
    -n: Nat, -ctx: SEM.SCtx, -outer: Scope(), cs: List<&2, A.CypherQueryClause>, -s1: Scope(),
    e: Rule<clauses{n, ctx, start(cs, outer), cs, s1}>,
    of: {j == branch{n, ctx, outer, A.query_single{cs, None{}}, None{}} : Judgment},
  }
  BranchReturns{
    -n: Nat, -ctx: SEM.SCtx, -outer: Scope(), cs: List<&2, A.CypherQueryClause>, pr: A.CypherProjection, -s1: Scope(), -post: Scope(),
    e1: Rule<clauses{n, ctx, start(cs, outer), cs, s1}>,
    e2: Rule<projection{s1, pr, False{}, post}>,
    of: {j == branch{n, ctx, outer, A.query_single{cs, Some{pr}}, Some{post}} : Judgment},
  }
  # after the last branch: a unit subquery leaves the scope as it was; one
  # that returns adds its columns, which may not rebind an outer name
  BranchesNone{
    -n: Nat, -ctx: SEM.SCtx, -outer: Scope(),
    of: {j == branches{n, ctx, outer, Nil{}, None{}, outer} : Judgment},
  }
  BranchesUnit{
    -n: Nat, -ctx: SEM.SCtx, -outer: Scope(),
    of: {j == branches{n, ctx, outer, Nil{}, Some{None{}}, outer} : Judgment},
  }
  BranchesJoin{
    -n: Nat, -ctx: SEM.SCtx, -outer: Scope(), -cols: Scope(),
    h: {SEM.names_bound_in(SEM.scope_names(cols), outer) == False{} : Bool},
    of: {j == branches{n, ctx, outer, Nil{}, Some{Some{cols}}, List.append(&2, ST.SVar, cols, outer)} : Judgment},
  }
  BranchesMore{
    -n: Nat, -ctx: SEM.SCtx, -outer: Scope(), -q: A.CypherQuery, -qs: List<&2, A.CypherQuery>, -first: Maybe<&2, Maybe<&2, Scope()>>, -post: Maybe<&2, Scope()>, -out: Scope(),
    e1: Rule<branch{n, ctx, outer, q, post}>,
    h: {agrees(first, post) == True{} : Bool},
    e2: Rule<branches{n, ctx, outer, qs, keep(first, post), out}>,
    of: {j == branches{n, ctx, outer, q <> qs, first, out} : Judgment},
  }

  # --- queries ---
  Single{
    -n: Nat, -ctx: SEM.SCtx, cs: List<&2, A.CypherQueryClause>, -s1: Scope(),
    e: Rule<clauses{n, ctx, Nil{}, cs, s1}>,
    of: {j == single{n, ctx, cs, None{}, None{}} : Judgment},
  }
  SingleReturns{
    -n: Nat, -ctx: SEM.SCtx, cs: List<&2, A.CypherQueryClause>, pr: A.CypherProjection, -s1: Scope(), -post: Scope(),
    e1: Rule<clauses{n, ctx, Nil{}, cs, s1}>,
    e2: Rule<projection{s1, pr, False{}, post}>,
    of: {j == single{n, ctx, cs, Some{pr}, columns_of(SEM.projection_has_star(pr), post)} : Judgment},
  }
  UnionEnd{
    -n: Nat, -ctx: SEM.SCtx, -prev: Maybe<&2, List<&2, String>>,
    of: {j == union{n, ctx, Nil{}, prev} : Judgment},
  }
  # each branch is a query, whose columns agree with the one before
  # (Union1 [5], Union2 [5])
  UnionMore{
    -n: Nat, -ctx: SEM.SCtx, cs: List<&2, A.CypherQueryClause>, pr: Maybe<&2, A.CypherProjection>, -qs: List<&2, A.CypherQuery>, -prev: Maybe<&2, List<&2, String>>, -cols: Maybe<&2, List<&2, String>>,
    e1: Rule<single{n, ctx, cs, pr, cols}>,
    h: {SEM.columns_match(prev, cols) == True{} : Bool},
    e2: Rule<union{n, ctx, qs, cols}>,
    of: {j == union{n, ctx, A.query_single{cs, pr} <> qs, prev} : Judgment},
  }
  QuerySingle{
    -n: Nat, -ctx: SEM.SCtx, cs: List<&2, A.CypherQueryClause>, pr: Maybe<&2, A.CypherProjection>, -cols: Maybe<&2, List<&2, String>>,
    e: Rule<single{n, ctx, cs, pr, cols}>,
    of: {j == query{n, ctx, A.query_single{cs, pr}} : Judgment},
  }
  QueryUnion{
    -n: Nat, -ctx: SEM.SCtx, qs: List<&2, A.CypherQuery>, all: Bool,
    e: Rule<union{n, ctx, qs, None{}}>,
    of: {j == query{n, ctx, A.query_union{qs, all}} : Judgment},
  }

# what a query is read with: the parameters' names, the procedures, and
# whether it is a lone CALL
def ctx_of(+q: A.CypherQuery, params: List<&2, String>, procedures: List<&2, PE.CypherProcedure>) -> SEM.SCtx:
  SEM.sctx{params, procedures, SEM.query_is_standalone_call(q)}

# A query ends with RETURN, an update, a CALL of a procedure with no
# outputs, or a CALL { } that returns nothing (the grammar's <single part
# query>; a lone CALL is a query of its own)
def ends_well(+q: A.CypherQuery) -> Bool:
  Bool.or(SEM.query_is_standalone_call(q), SEM.query_ends_ok(q))

# valid with subqueries nested at most n deep
def ValidWithin(n: Nat, +q: A.CypherQuery, +params: List<&2, String>, +procedures: List<&2, PE.CypherProcedure>) -> Type:
  {ends_well(q) == True{} : Bool} & Rule<query{n, ctx_of(q, params, procedures), q}>

def Valid(+q: A.CypherQuery, +params: List<&2, String>, +procedures: List<&2, PE.CypherProcedure>) -> Type:
  Sigma<&1, &1, Nat, n => ValidWithin(n, q, params, procedures)>
