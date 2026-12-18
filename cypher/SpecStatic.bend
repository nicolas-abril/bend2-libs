# Which expressions are valid before anything runs: typing rules, written as on
# paper. The static check (Semantic.sx) is proved to decide them
# (SpecStaticLaws.bend). No order of checking, no error and no algorithm is
# here; the tables of types the rules read are in StaticTypes.bend.
#
# An expression is read in one of two ways (the grammar's <boolean primary>
# ::= <pattern expression> | <predicate>; see spec/SEMANTICS.md, section 4):
#   s; a |- e : t      its value is read, and has type t        HasType(s, a, e, t)
#   s; a |- e test     its truth is tested                      IsTest(s, a, e)
# where s is the scope, the names an expression may use with their types, and a
# says if an aggregation may stand there. A pattern (a)-->(b) has no value: no
# rule gives it a type.
#
# Sources: the official TCK's scenarios that "should be raised at compile time"
# (named below as Feature [scenario]), the grammar, openCypher 9. Clauses
# (which scope an expression is checked in, what a clause adds to it) are a
# later part: `s |- clause => s'` can be a judgment beside these.
import Base
import ./Ast.bend as A
import ./Tokens.bend as T
import ./Runtime.bend as R
import ./StaticTypes.bend as ST

def Scope() -> Data:
  ST.Scope()

def Exprs() -> Data:
  List<&2, A.CypherExpr>

def Types() -> Data:
  List<&2, ST.SType>

# --- What is in an expression -----------------------------------------------------

# an optional part, as the list of none or one before others
def opt(m: Maybe<&2, A.CypherExpr>, rest: Exprs()) -> Exprs():
  match m:
    case None{}:
      rest
    case Some{e}:
      e <> rest

def entry_values(items: List<&2, A.CypherMapEntryExpr>) -> Exprs():
  match items:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry_expr{_, e} <> rest:
      e <> entry_values(rest)

# the type all of the types have, if they agree
def join_all(ts: Types()) -> ST.SType:
  match ts:
    case Nil{}:
      ST.st_null{}
    case t <> rest:
      ST.st_join(t, join_all(rest))

def first(ts: Types()) -> ST.SType:
  match ts:
    case Nil{}:
      ST.st_null{}
    case t <> _:
      t

# --- What is in a pattern -------------------------------------------------------------

# an expression as it is read where it stands, and what it may use there
type Reading is Data:
  as_value{scope: List<&2, ST.SVar>, agg: ST.SAgg, e: A.CypherExpr}
  as_test{scope: List<&2, ST.SVar>, agg: ST.SAgg, e: A.CypherExpr}

def value_in(+s: Scope(), m: Maybe<&2, A.CypherExpr>, rest: List<&2, Reading>) -> List<&2, Reading>:
  match m:
    case None{}:
      rest
    case Some{e}:
      as_value{s, ST.sagg_forbidden{}, e} <> rest

def test_in(+s: Scope(), m: Maybe<&2, A.CypherExpr>, rest: List<&2, Reading>) -> List<&2, Reading>:
  match m:
    case None{}:
      rest
    case Some{e}:
      as_test{s, ST.sagg_forbidden{}, e} <> rest

# The expressions written in a pattern. A property map is read where every name
# of the pattern is bound (all). So is a relationship's inline WHERE, but its own
# name is the one relationship it tests, also where the pattern has a length. A
# node's inline WHERE may name that node and what is bound outside the pattern
# (s), not the pattern's other names. None can aggregate (MatchWhere1 [15]).
def node_readings(chi: A.CypherNodePattern, +all: Scope(), +s: Scope(), rest: List<&2, Reading>) -> List<&2, Reading>:
  match chi:
    case A.cypher_node_pattern{x, _, props, where_expr}:
      value_in(all, props, test_in(ST.bind_maybe(x, ST.st_node{}, s), where_expr, rest))

def segments_readings(segments: List<&2, A.CypherRelationshipSegment>, +all: Scope(), +s: Scope(), rest: List<&2, Reading>) -> List<&2, Reading>:
  match segments:
    case Nil{}:
      rest
    case A.cypher_relationship_segment{A.cypher_relationship_pattern{_, x, _, _, props, where_expr}, chi} <> more:
      value_in(all, props, test_in(ST.bind_maybe(x, ST.st_rel{}, all), where_expr, node_readings(chi, all, s, segments_readings(more, all, s, rest))))

def part_chain(part: A.CypherPatternPart) -> A.CypherPatternChain:
  match part:
    case A.pattern_part_anonymous{chain}:
      chain
    case A.pattern_part_named{_, chain}:
      chain
    case A.pattern_part_shortest{_, _, chain}:
      chain

def chain_readings(chain: A.CypherPatternChain, +all: Scope(), +s: Scope(), rest: List<&2, Reading>) -> List<&2, Reading>:
  match chain:
    case A.cypher_pattern_chain{chi, segments}:
      segments_readings(segments, all, s, node_readings(chi, all, s, rest))

def parts_readings(parts: List<&2, A.CypherPatternPart>, +all: Scope(), +s: Scope()) -> List<&2, Reading>:
  match parts:
    case Nil{}:
      Nil{}
    case part <> rest:
      chain_readings(part_chain(part), all, s, parts_readings(rest, all, s))

def readings(+pattern: A.CypherPattern, +s: Scope()) -> List<&2, Reading>:
  match pattern:
    case A.cypher_pattern{+parts}:
      parts_readings(parts, ST.bind_parts(parts, s), s)

# --- The judgments and their rules --------------------------------------------------------

type Judgment is Data:
  # s; a |- e : t
  has_type{s: List<&2, ST.SVar>, a: ST.SAgg, e: A.CypherExpr, t: ST.SType}
  # s; a |- e test
  is_test{s: List<&2, ST.SVar>, a: ST.SAgg, e: A.CypherExpr}
  # s; a |- e1 : t1, ..., en : tn
  have_types{s: List<&2, ST.SVar>, a: ST.SAgg, es: List<&2, A.CypherExpr>, ts: List<&2, ST.SType>}
  # every one is valid as it is read
  are_valid{rs: List<&2, Reading>}

def is_sign(op: A.CypherUnaryOp) -> Bool:
  match op:
    case A.unary_not{}:
      False{}
    case _:
      True{}

# an optional condition
def test_if(+s: Scope(), +a: ST.SAgg, m: Maybe<&2, A.CypherExpr>) -> List<&2, Reading>:
  match m:
    case None{}:
      Nil{}
    case Some{e}:
      [as_test{s, a, e}]

# what a CASE's WHEN is: a condition, or a value the CASE's input is compared with
def when_reading(input: Maybe<&2, A.CypherExpr>, s: Scope(), a: ST.SAgg, w: A.CypherExpr) -> Reading:
  match input:
    case None{}:
      as_test{s, a, w}
    case Some{_}:
      as_value{s, a, w}

# Valid<j>: the judgment j follows from the rules. One constructor for each
# rule: the Valid fields are its premises, h its side conditions, and `of` says
# what it concludes. (A `-` field is only written down, never computed with.)
type Valid<-j: Judgment> is Data:
  # --- values ---
  Literal{
    -s: Scope(), -a: ST.SAgg, -v: A.CypherValue,
    of: {j == has_type{s, a, A.expr_literal{v}, ST.type_of(v)} : Judgment},
  }
  # a name must be bound (Return1 [2], Comparison1 [17], Literals8 [22])
  Variable{
    -s: Scope(), -a: ST.SAgg, -x: String, -t: ST.SType,
    h: {ST.scope_get(x, s) == Some{t} : Maybe<&2, ST.SType>},
    of: {j == has_type{s, a, A.expr_variable{x}, t} : Judgment},
  }
  Parameter{
    -s: Scope(), -a: ST.SAgg, -x: String,
    of: {j == has_type{s, a, A.expr_parameter{x}, ST.st_any{}} : Judgment},
  }
  # e.k (Map1 [6], Graph6 [9], MatchWhere1 [14])
  Property{
    -s: Scope(), -a: ST.SAgg, -e: A.CypherExpr, -k: String, -t: ST.SType, -r: ST.SType,
    e1: Valid<has_type{s, a, e, t}>,
    h: {ST.property_type(t) == Some{r} : Maybe<&2, ST.SType>},
    of: {j == has_type{s, a, A.expr_property{e, k}, r} : Judgment},
  }
  # e:L
  LabelTest{
    -s: Scope(), -a: ST.SAgg, -e: A.CypherExpr, -l: String, -t: ST.SType,
    e1: Valid<has_type{s, a, e, t}>,
    of: {j == has_type{s, a, A.expr_label_test{e, l}, ST.st_bool{}} : Judgment},
  }
  # e[i] (List1 [6])
  Index{
    -s: Scope(), -a: ST.SAgg, -e: A.CypherExpr, -i: A.CypherExpr, -t: ST.SType, -ti: ST.SType, -r: ST.SType,
    e1: Valid<has_type{s, a, e, t}>,
    e2: Valid<has_type{s, a, i, ti}>,
    h: {ST.index_type(t) == Some{r} : Maybe<&2, ST.SType>},
    of: {j == has_type{s, a, A.expr_index{e, i}, r} : Judgment},
  }
  # e[i..k], each bound optional
  Slice{
    -s: Scope(), -a: ST.SAgg, -e: A.CypherExpr, i: Maybe<&2, A.CypherExpr>, k: Maybe<&2, A.CypherExpr>, by: Maybe<&2, A.CypherExpr>, -t: ST.SType, -ts: Types(),
    e1: Valid<has_type{s, a, e, t}>,
    e2: Valid<have_types{s, a, opt(i, opt(k, opt(by, Nil{}))), ts}>,
    of: {j == has_type{s, a, A.expr_slice{e, i, k, by}, ST.slice_type(t)} : Judgment},
  }
  # NOT e (Boolean4 [4]; of a pattern, Pattern1)
  Not{
    -s: Scope(), -a: ST.SAgg, -e: A.CypherExpr,
    e1: Valid<is_test{s, a, e}>,
    of: {j == has_type{s, a, A.expr_unary{A.unary_not{}, e}, ST.st_bool{}} : Judgment},
  }
  # +e, -e
  Sign{
    -s: Scope(), -a: ST.SAgg, op: A.CypherUnaryOp, -e: A.CypherExpr, -t: ST.SType,
    e1: Valid<has_type{s, a, e, t}>,
    h: {is_sign(op) == True{} : Bool},
    of: {j == has_type{s, a, A.expr_unary{op, e}, ST.numeric_type(t, ST.st_int{})} : Judgment},
  }
  # AND, OR, XOR: both operands are truths (Boolean1-3 [8])
  Logic{
    -s: Scope(), -a: ST.SAgg, op: A.CypherBinaryOp, -e: A.CypherExpr, -f: A.CypherExpr,
    h: {ST.is_logic(op) == True{} : Bool},
    e1: Valid<is_test{s, a, e}>,
    e2: Valid<is_test{s, a, f}>,
    of: {j == has_type{s, a, A.expr_binary{op, e, f}, ST.st_bool{}} : Judgment},
  }
  # every other operator: both operands are values
  Operator{
    -s: Scope(), -a: ST.SAgg, op: A.CypherBinaryOp, -e: A.CypherExpr, -f: A.CypherExpr, -t: ST.SType, -u: ST.SType, -r: ST.SType,
    e1: Valid<has_type{s, a, e, t}>,
    e2: Valid<has_type{s, a, f, u}>,
    h: {ST.operator_type(op, t, u) == Some{r} : Maybe<&2, ST.SType>},
    of: {j == has_type{s, a, A.expr_binary{op, e, f}, r} : Judgment},
  }
  # f(e1, ..., en), f not an aggregation (so without DISTINCT)
  Call{
    -s: Scope(), -a: ST.SAgg, -f: String, es: Exprs(), -ts: Types(), -r: ST.SType,
    hf: {ST.function_kind(String.to_lower(f)) == ST.function_plain{} : ST.SFunction},
    hr: {ST.is_free_rand(String.to_lower(f), a) == False{} : Bool},
    e1: Valid<have_types{s, a, es, ts}>,
    h: {ST.call_type(String.to_lower(f), first(ts)) == Some{r} : Maybe<&2, ST.SType>},
    of: {j == has_type{s, a, A.expr_function{f, es, False{}}, r} : Judgment},
  }
  # an aggregation stands only where one is allowed, and not in another
  # (MatchWhere1 [15], WithOrderBy2 [25], Return6 [14])
  Aggregate{
    -s: Scope(), -f: String, es: Exprs(), -d: Bool, -ts: Types(), -r: ST.SType,
    hf: {ST.function_kind(String.to_lower(f)) == ST.function_aggregate{} : ST.SFunction},
    e1: Valid<have_types{s, ST.sagg_inside{}, es, ts}>,
    h: {ST.call_type(String.to_lower(f), first(ts)) == Some{r} : Maybe<&2, ST.SType>},
    of: {j == has_type{s, ST.sagg_allowed{}, A.expr_function{f, es, d}, r} : Judgment},
  }
  CountStar{
    -s: Scope(),
    of: {j == has_type{s, ST.sagg_allowed{}, A.expr_count_star{}, ST.st_int{}} : Judgment},
  }
  # shortestPath(pattern), allShortestPaths(pattern)
  Shortest{
    -s: Scope(), -a: ST.SAgg, -f: String, p: A.CypherPattern,
    hf: {ST.function_kind(String.to_lower(f)) == ST.function_shortest{} : ST.SFunction},
    e1: Valid<is_test{s, a, A.expr_pattern{p}}>,
    of: {j == has_type{s, a, A.expr_function{f, [A.expr_pattern{p}], False{}}, ST.st_any{}} : Judgment},
  }
  # CASE input WHEN w THEN t ... END: the rest of it is a CASE without this
  # branch (c: the branch's copy of the input)
  CaseWhen{
    -s: Scope(), -a: ST.SAgg, input: Maybe<&2, A.CypherExpr>, c: Maybe<&2, A.CypherExpr>, -w: A.CypherExpr, -e: A.CypherExpr, -rest: List<&2, A.CypherCaseBranch>, other: Maybe<&2, A.CypherExpr>, -tc: Types(), -t: ST.SType, -r: ST.SType,
    e0: Valid<have_types{s, a, opt(c, Nil{}), tc}>,
    e1: Valid<are_valid{[when_reading(input, s, a, w)]}>,
    e2: Valid<has_type{s, a, e, t}>,
    e3: Valid<has_type{s, a, A.expr_case{input, rest, other}, r}>,
    of: {j == has_type{s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, ST.st_join(t, r)} : Judgment},
  }
  # no branch left: the ELSE's value, or null
  CaseElse{
    -s: Scope(), -a: ST.SAgg, input: Maybe<&2, A.CypherExpr>, other: Maybe<&2, A.CypherExpr>, -ti: Types(), -ts: Types(),
    e1: Valid<have_types{s, a, opt(input, Nil{}), ti}>,
    e2: Valid<have_types{s, a, opt(other, Nil{}), ts}>,
    of: {j == has_type{s, a, A.expr_case{input, Nil{}, other}, join_all(ts)} : Judgment},
  }
  ListOf{
    -s: Scope(), -a: ST.SAgg, es: Exprs(), -ts: Types(),
    e1: Valid<have_types{s, a, es, ts}>,
    of: {j == has_type{s, a, A.expr_list{es}, ST.st_list{join_all(ts)}} : Judgment},
  }
  MapOf{
    -s: Scope(), -a: ST.SAgg, items: List<&2, A.CypherMapEntryExpr>, -ts: Types(),
    e1: Valid<have_types{s, a, entry_values(items), ts}>,
    of: {j == has_type{s, a, A.expr_map{items}, ST.st_map{}} : Judgment},
  }
  # [x IN e WHERE w | f]
  Comprehension{
    -s: Scope(), -a: ST.SAgg, -x: String, -e: A.CypherExpr, w: Maybe<&2, A.CypherExpr>, -f: A.CypherExpr, -t: ST.SType, -u: ST.SType,
    e1: Valid<has_type{s, a, e, t}>,
    e2: Valid<are_valid{test_if(ST.bind(x, ST.st_elem(t), s), ST.local(a), w)}>,
    e3: Valid<has_type{ST.bind(x, ST.st_elem(t), s), ST.local(a), f, u}>,
    of: {j == has_type{s, a, A.expr_list_comprehension{x, e, w, f}, ST.st_list{u}} : Judgment},
  }
  # all(x IN e WHERE w), any, none, single (Quantifier1-4 [15, 16])
  Quantifier{
    -s: Scope(), -a: ST.SAgg, -q: A.CypherQuantifierKind, -x: String, -e: A.CypherExpr, -w: A.CypherExpr, -t: ST.SType,
    e1: Valid<has_type{s, a, e, t}>,
    e2: Valid<is_test{ST.bind(x, ST.st_elem(t), s), ST.local(a), w}>,
    of: {j == has_type{s, a, A.expr_quantifier{q, x, e, w}, ST.st_bool{}} : Judgment},
  }
  # reduce(y = i, x IN e | f): i's value where the list is empty, else f's. The
  # accumulator's own type is not known: it has i's, then f's.
  Reduce{
    -s: Scope(), -a: ST.SAgg, -y: String, -i: A.CypherExpr, -x: String, -e: A.CypherExpr, -f: A.CypherExpr, -ti: ST.SType, -t: ST.SType, -u: ST.SType,
    e1: Valid<has_type{s, a, i, ti}>,
    e2: Valid<has_type{s, a, e, t}>,
    e3: Valid<has_type{ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(t), s)), ST.local(a), f, u}>,
    of: {j == has_type{s, a, A.expr_reduce{y, i, x, e, f}, ST.st_join(ti, u)} : Judgment},
  }
  # exists(pattern): the pattern may introduce names, for itself
  Exists{
    -s: Scope(), -a: ST.SAgg, p: A.CypherPattern,
    e1: Valid<are_valid{readings(p, s)}>,
    of: {j == has_type{s, a, A.expr_exists{p}, ST.st_bool{}} : Judgment},
  }
  # [pattern WHERE w | e]: w and e may use the names the pattern introduces
  PatternComprehension{
    -s: Scope(), -a: ST.SAgg, x: String, p: A.CypherPattern, w: Maybe<&2, A.CypherExpr>, e: A.CypherExpr, -t: ST.SType,
    e1: Valid<are_valid{readings(p, s)}>,
    e2: Valid<are_valid{test_if(ST.bind_pattern(p, s), ST.sagg_forbidden{}, w)}>,
    e3: Valid<has_type{ST.bind_pattern(p, s), ST.local(a), e, t}>,
    of: {j == has_type{s, a, A.expr_pattern_comprehension{x, p, w, e}, ST.st_list{t}} : Judgment},
  }
  # EXISTS { query }, COUNT { query }: that the query is valid is a judgment on
  # clauses, not stated yet
  ExistsQuery{
    -s: Scope(), -a: ST.SAgg, -q: List<&2, T.CypherToken>,
    of: {j == has_type{s, a, A.expr_exists_subquery{q}, ST.st_bool{}} : Judgment},
  }
  CountQuery{
    -s: Scope(), -a: ST.SAgg, -q: List<&2, T.CypherToken>,
    of: {j == has_type{s, a, A.expr_count_subquery{q}, ST.st_int{}} : Judgment},
  }
  # (no rule for a pattern, *, or the evaluator's internal expr_all)

  # --- truths ---
  # a value that may be a Boolean or null (Pattern1 [11])
  TestValue{
    -s: Scope(), -a: ST.SAgg, -e: A.CypherExpr, -t: ST.SType,
    e1: Valid<has_type{s, a, e, t}>,
    h: {ST.may_be_bool(t) == True{} : Bool},
    of: {j == is_test{s, a, e} : Judgment},
  }
  # a pattern, all of whose names are bound (Pattern1 [10])
  TestPattern{
    -s: Scope(), -a: ST.SAgg, p: A.CypherPattern,
    h: {ST.bound_in(ST.bind_pattern(p, Nil{}), s) == True{} : Bool},
    e1: Valid<are_valid{readings(p, s)}>,
    of: {j == is_test{s, a, A.expr_pattern{p}} : Judgment},
  }

  # --- several expressions ---
  NoTypes{
    -s: Scope(), -a: ST.SAgg,
    of: {j == have_types{s, a, Nil{}, Nil{}} : Judgment},
  }
  MoreTypes{
    -s: Scope(), -a: ST.SAgg, -e: A.CypherExpr, es: Exprs(), -t: ST.SType, -ts: Types(),
    e1: Valid<has_type{s, a, e, t}>,
    e2: Valid<have_types{s, a, es, ts}>,
    of: {j == have_types{s, a, e <> es, t <> ts} : Judgment},
  }
  NoReadings{
    of: {j == are_valid{Nil{}} : Judgment},
  }
  ValueReading{
    -s: Scope(), -a: ST.SAgg, -e: A.CypherExpr, -t: ST.SType, -rs: List<&2, Reading>,
    e1: Valid<has_type{s, a, e, t}>,
    e2: Valid<are_valid{rs}>,
    of: {j == are_valid{as_value{s, a, e} <> rs} : Judgment},
  }
  TestReading{
    -s: Scope(), -a: ST.SAgg, -e: A.CypherExpr, -rs: List<&2, Reading>,
    e1: Valid<is_test{s, a, e}>,
    e2: Valid<are_valid{rs}>,
    of: {j == are_valid{as_test{s, a, e} <> rs} : Judgment},
  }

def HasType(-s: Scope(), -a: ST.SAgg, -e: A.CypherExpr, -t: ST.SType) -> Data:
  Valid<has_type{s, a, e, t}>

def IsTest(-s: Scope(), -a: ST.SAgg, -e: A.CypherExpr) -> Data:
  Valid<is_test{s, a, e}>

# --- What a valid expression does when it runs ---------------------------------------------
# An accepted expression gives a value of its type, or one of the errors that
# only show at run time: never a name that is not bound, an aggregation or a *
# out of place, or an expression that has no evaluation.

# v is a value of type t (null is one of every type)
def fits(v: A.CypherValue, +t: ST.SType) -> Bool:
  match v:
    case A.cypher_null{}:
      True{}
    case A.cypher_bool{_}:
      ST.tag_in(t, [0, 2])
    case A.cypher_integer{_}:
      ST.tag_in(t, [0, 3])
    case A.cypher_float{_}:
      ST.tag_in(t, [0, 4])
    case A.cypher_string{_}:
      ST.tag_in(t, [0, 5])
    case A.cypher_list{Nil{}}:
      ST.tag_in(t, [0, 6])
    case A.cypher_list{x <> rest}:
      Bool.and(ST.tag_in(t, [0, 6]), Bool.and(fits(x, ST.st_elem(t)), fits(A.cypher_list{rest}, t)))
    case A.cypher_map{_}:
      ST.tag_in(t, [0, 7])
    # (a stored value is no node, relationship or path)
    case A.cypher_node{_}:
      Bool.and(ST.tag_in(t, [0, 8]), Bool.not(ST.st_is_value(t)))
    case A.cypher_relationship{_}:
      Bool.and(ST.tag_in(t, [0, 9]), Bool.not(ST.st_is_value(t)))
    case A.cypher_path{_}:
      Bool.and(ST.tag_in(t, [0, 10]), Bool.not(ST.st_is_value(t)))
    # bytes, points and temporal values have no static type
    case _:
      ST.tag_in(t, [0])

# a row that agrees with a scope: every name in it is bound, to a value of its type
type Bound<-x: String, -t: ST.SType, -u: List<&2, R.CypherBinding>> is Data:
  Bound{v: A.CypherValue, hv: {R.env_get(x, u) == Some{v} : Maybe<&2, A.CypherValue>}, ht: {fits(v, t) == True{} : Bool}}

def RowFits(-s: Scope(), -u: List<&2, R.CypherBinding>) -> Type:
  @+x: String -> @-t: ST.SType -> @h: {ST.scope_get(x, s) == Some{t} : Maybe<&2, ST.SType>} -> Bound<x, t, u>

# The errors a valid expression may end in. In the TCK they are "raised at
# runtime".
def may_fail(error: R.CypherRuntimeError) -> Bool:
  match error:
    # $p was not given
    case R.runtime_missing_parameter{_}:
      True{}
    # an operand whose wrong type was not known before (Map2 [6-8],
    # List11 [5], TypeConversion1-4, Graph3 [9], Graph4 [6]), or that is no truth
    case R.runtime_type_error{_, _}:
      True{}
    case R.runtime_non_boolean{_}:
      True{}
    case R.runtime_incomparable_values{_, _}:
      True{}
    # an argument out of range (List11 [4], Aggregation6 [3-5]), or too many
    case R.runtime_argument_error{_, _}:
      True{}
    case R.runtime_function_arity{_, _, _}:
      True{}
    # only a name in a namespace is looked up at run time
    case R.runtime_unknown_function{name}:
      String.contains(name, ".")
    # arithmetic: integers have 64 bits, and none is divided by 0
    case R.runtime_division_by_zero{}:
      True{}
    case R.runtime_integer_overflow{}:
      True{}
    case R.runtime_invalid_index{}:
      True{}
    case R.runtime_invalid_slice{_}:
      True{}
    # a deleted node or relationship was read (Return2 [15-17])
    case R.runtime_missing_graph_entity{_, _}:
      True{}
    case R.runtime_semantic_error{category, _}:
      String.eq(category, "EntityNotFound")
    case _:
      False{}

# what may come of a valid expression of type t
def Outcome(r: R.CypherEval<A.CypherValue>, t: ST.SType) -> Type:
  match r:
    case R.eval_ok{v}:
      {fits(v, t) == True{} : Bool}
    case R.eval_error{error}:
      {may_fail(error) == True{} : Bool}
