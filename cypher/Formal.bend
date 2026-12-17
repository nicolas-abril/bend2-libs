# The semantics of Cypher expressions: what an expression gives in a row of a
# graph, written from the sources and not from the evaluator. FormalLaws.bend
# states that the evaluator's answer is the one this file gives.
#
# Sources, by precedence: the openCypher TCK (a feature and its scenario, as in
# "List3 [9]"), the openCypher 9 reference, the adopted CIPs, and where they
# are silent, Neo4j. The rules of "Formal Semantics of the Language Cypher"
# (Francis et al., arXiv:1802.09984v2; below, the paper), section 6.1, are the
# rules here for what it covers: values, variables, functions, logic, IS NULL,
# strings' predicates, =, <>, IN, <, <=, >, >=, e[e'], slices, lists, maps, e.k.
#
# meaning(e, u) is the paper's [[e]]_{G,u}, as an outcome (Outcome.bend): a
# value, a runtime error of a category, or undefined, where no source says.
#
# Undefined cases, all of them:
# - =, <>, IN, <, <=, >, >= that need to compare two byte strings or two points
#   (FormalEq.bend), and <, <=, >, >= that need to compare two nodes, two
#   relationships, two paths or two maps without nulls (FormalOrder.bend): the
#   CIP leaves these orders to implementations;
# - + on two byte strings (FormalArith.bend), and a slice with a step: no
#   source has them;
# - v.k where the temporal value v has no component k, or v is a point;
# - rand(): any float from 0 (included) to 1 (excluded) is right, so it has no
#   one value;
# - count(*), aggregating functions and the two other marks a projection
#   replaces (*, the list of a predicate's results): an expression has no value
#   of these in one row. They are the clauses' semantics.
#
# The category of an error is that of the first one met, reading an
# expression's parts from left to right; no source fixes this order. Parts that
# are not needed are not read: what is after a false in AND, after a true in OR
# (as in Neo4j), and after the branch a CASE takes (openCypher 9).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternExprEval.bend as PX
import ./Temporal.bend as T
import ./Outcome.bend as O
import ./FormalStrings.bend as FS
import ./FormalOrder.bend as FO
import ./FormalIndex.bend as FI
import ./FormalEq.bend as FQ
import ./FormalArith.bend as FA
import ./SpecFunctions.bend as SF
import ./Word64.bend as W

# u(a): the value the row gives the name, the first binding of it
def record_get(+name: String, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match u:
    case Nil{}:
      None{}
    case R.cypher_binding{key, value} <> rest:
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(name, key), Some{value}, record_get(name, rest))

def given(found: Maybe<&2, A.CypherValue>, otherwise: String) -> O.Outcome:
  match found:
    case None{}:
      O.fails{otherwise}
    case Some{value}:
      O.gives{value}

# --- Logic -------------------------------------------------------------------
# The truth tables of CIP2016-06-14 and of the paper (Boolean1 to Boolean4). A
# value that is neither a truth value nor null is a TypeError (Boolean1 [7] and
# its like, which refuse them when they can be seen before running).

def v_not(v: A.CypherValue) -> O.Outcome:
  match v:
    case A.cypher_bool{b}:
      O.gives{A.cypher_bool{Bool.not(b)}}
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case _:
      O.type_error()

# true AND b is b; null AND b is false when b is, else null
def true_and(b: A.CypherValue) -> O.Outcome:
  match b:
    case A.cypher_bool{y}:
      O.gives{A.cypher_bool{y}}
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case _:
      O.type_error()

def null_and(b: A.CypherValue) -> O.Outcome:
  match b:
    case A.cypher_bool{False{}}:
      O.gives{A.cypher_bool{False{}}}
    case A.cypher_bool{True{}}:
      O.gives{A.cypher_null{}}
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case _:
      O.type_error()

# a AND b, from the value of a: false decides, whatever b is
def conj(a: A.CypherValue, b: O.Outcome) -> O.Outcome:
  match a:
    case A.cypher_bool{False{}}:
      O.gives{A.cypher_bool{False{}}}
    case A.cypher_bool{True{}}:
      O.on(b, true_and)
    case A.cypher_null{}:
      O.on(b, null_and)
    case _:
      O.on(b, _ => O.type_error())

# false OR b is b; null OR b is true when b is, else null
def null_or(b: A.CypherValue) -> O.Outcome:
  match b:
    case A.cypher_bool{True{}}:
      O.gives{A.cypher_bool{True{}}}
    case A.cypher_bool{False{}}:
      O.gives{A.cypher_null{}}
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case _:
      O.type_error()

# a OR b, from the value of a: true decides, whatever b is
def disj(a: A.CypherValue, b: O.Outcome) -> O.Outcome:
  match a:
    case A.cypher_bool{True{}}:
      O.gives{A.cypher_bool{True{}}}
    case A.cypher_bool{False{}}:
      O.on(b, true_and)
    case A.cypher_null{}:
      O.on(b, null_or)
    case _:
      O.on(b, _ => O.type_error())

# null if either is null; else whether they differ
def v_xor(a: A.CypherValue, b: A.CypherValue) -> O.Outcome:
  match a b:
    case A.cypher_bool{True{}} A.cypher_bool{y}:
      O.gives{A.cypher_bool{Bool.not(y)}}
    case A.cypher_bool{False{}} A.cypher_bool{y}:
      O.gives{A.cypher_bool{y}}
    case A.cypher_bool{_} A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case A.cypher_null{} A.cypher_bool{_}:
      O.gives{A.cypher_null{}}
    case A.cypher_null{} A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case _ _:
      O.type_error()

# a IS NULL, of every value (Null1)
def v_is_null(a: A.CypherValue) -> O.Outcome:
  match a:
    case A.cypher_null{}:
      O.gives{A.cypher_bool{True{}}}
    case _:
      O.gives{A.cypher_bool{False{}}}

def v_is_not_null(a: A.CypherValue) -> O.Outcome:
  match a:
    case A.cypher_null{}:
      O.gives{A.cypher_bool{False{}}}
    case _:
      O.gives{A.cypher_bool{True{}}}

def v_unary(op: A.CypherUnaryOp, a: A.CypherValue) -> O.Outcome:
  match op:
    case A.unary_not{}:
      v_not(a)
    case A.unary_plus{}:
      FA.v_plus(a)
    case A.unary_minus{}:
      FA.v_minus(a)

# a binary operator on the value of its left operand and the outcome of its
# right one (which IS NULL does not have: the tree's is a filler)
def v_binary(op: A.CypherBinaryOp, a: A.CypherValue, b: O.Outcome) -> O.Outcome:
  match op:
    case A.binary_and{}:
      conj(a, b)
    case A.binary_or{}:
      disj(a, b)
    case A.binary_xor{}:
      O.on(b, y => v_xor(a, y))
    case A.binary_is_null{}:
      v_is_null(a)
    case A.binary_is_not_null{}:
      v_is_not_null(a)
    case A.binary_eq{}:
      O.on(b, y => FQ.v_eq(a, y))
    case A.binary_neq{}:
      O.on(b, y => FQ.v_neq(a, y))
    case A.binary_in{}:
      O.on(b, y => FQ.v_in(a, y))
    case A.binary_lt{}:
      O.on(b, y => FO.v_lt(a, y))
    case A.binary_le{}:
      O.on(b, y => FO.v_le(a, y))
    case A.binary_gt{}:
      O.on(b, y => FO.v_gt(a, y))
    case A.binary_ge{}:
      O.on(b, y => FO.v_ge(a, y))
    case A.binary_starts_with{}:
      O.on(b, y => FS.v_starts_with(a, y))
    case A.binary_ends_with{}:
      O.on(b, y => FS.v_ends_with(a, y))
    case A.binary_contains{}:
      O.on(b, y => FS.v_contains(a, y))
    case A.binary_add{}:
      O.on(b, y => FA.v_add(a, y))
    case A.binary_sub{}:
      O.on(b, y => FA.v_sub(a, y))
    case A.binary_mul{}:
      O.on(b, y => FA.v_mul(a, y))
    case A.binary_div{}:
      O.on(b, y => FA.v_div(a, y))
    case A.binary_mod{}:
      O.on(b, y => FA.v_mod(a, y))
    case A.binary_pow{}:
      O.on(b, y => FA.v_pow(a, y))

# --- Properties, labels, elements ----------------------------------------------

# the value of key k among a map's entries, null where none has the key
def entry(+k: String, entries: List<&2, A.CypherMapEntry>) -> A.CypherValue:
  match entries:
    case Nil{}:
      A.cypher_null{}
    case A.cypher_map_entry{key, value} <> rest:
      Bool.pick(A.CypherValue, String.eq(k, key), value, entry(k, rest))

# what is read of an entity, unless it was deleted (its id is marked
# "deleted:"): Return2 [15] to [17], "Fail when returning properties of deleted
# nodes", labels of deleted nodes, and properties of deleted relationships
def alive(id: String, value: A.CypherValue) -> O.Outcome:
  Bool.pick(O.Outcome, String.starts_with(id, "deleted:"), O.fails{"EntityNotFound"}, O.gives{value})

def component(found: Maybe<&2, A.CypherValue>) -> O.Outcome:
  match found:
    case None{}:
      O.undefined{}
    case Some{value}:
      O.gives{value}

# v.k. A node or a relationship value carries its properties as they are in the
# graph (that they are is a fact about the clauses, not about expressions). On
# null, null (Map1 [2], Graph6 [3]); on a temporal value, its components
# (Temporal5), which are still the evaluator's (Temporal.temporal_property); on
# a value of another type, a TypeError (Map1 [6], Graph6 [9])
def v_key(+v: A.CypherValue, +k: String) -> O.Outcome:
  match v:
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case A.cypher_map{entries}:
      O.gives{entry(k, entries)}
    case A.cypher_node{A.cypher_node_value{id, _, properties}}:
      alive(id, entry(k, properties))
    case A.cypher_relationship{A.cypher_relationship_value{id, _, _, _, properties}}:
      alive(id, entry(k, properties))
    case A.cypher_date{_}:
      component(T.temporal_property(v, k))
    case A.cypher_time{_, _}:
      component(T.temporal_property(v, k))
    case A.cypher_local_time{_}:
      component(T.temporal_property(v, k))
    case A.cypher_local_datetime{_, _}:
      component(T.temporal_property(v, k))
    case A.cypher_datetime{_, _, _, _}:
      component(T.temporal_property(v, k))
    case A.cypher_duration{_}:
      component(T.temporal_property(v, k))
    case A.cypher_point{_}:
      O.undefined{}
    case _:
      O.type_error()

def one_of(+label: String, labels: List<&2, String>) -> Bool:
  match labels:
    case Nil{}:
      False{}
    case other <> rest:
      Bool.pick(Bool, String.eq(other, label), True{}, one_of(label, rest))

# v:label: whether the node has the label, or the relationship the type (Graph5)
def v_label(v: A.CypherValue, +label: String) -> O.Outcome:
  match v:
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case A.cypher_node{A.cypher_node_value{id, labels, _}}:
      alive(id, A.cypher_bool{one_of(label, labels)})
    case A.cypher_relationship{A.cypher_relationship_value{_, kind, _, _, _}}:
      O.gives{A.cypher_bool{String.eq(kind, label)}}
    case _:
      O.type_error()

# v[i]: an element of a list (FormalIndex.bend), or v's property i, a string
# (Map2, Graph7)
def v_element(v: A.CypherValue, i: A.CypherValue) -> O.Outcome:
  match v i:
    case A.cypher_null{} _:
      O.gives{A.cypher_null{}}
    case _ A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case A.cypher_list{ws} _:
      FI.v_index(ws, i)
    case _ A.cypher_string{k}:
      v_key(v, k)
    case _ _:
      O.type_error()

# a slice's bound: an integer or null, or omitted; another value is a TypeError
def on_bound(written: Bool, o: O.Outcome, f: FI.Bound -> O.Outcome) -> O.Outcome:
  match written o:
    case False{} _:
      f(FI.at{None{}})
    case True{} O.gives{A.cypher_integer{n}}:
      f(FI.at{Some{n}})
    case True{} O.gives{A.cypher_null{}}:
      f(FI.nowhere{})
    case True{} O.gives{_}:
      O.type_error()
    case True{} other:
      other

# a step has no meaning
def stepless(stepped: Bool, o: O.Outcome) -> O.Outcome:
  match stepped:
    case True{}:
      O.undefined{}
    case False{}:
      o

def written(m: Maybe<&2, A.CypherExpr>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

# --- Lists and maps --------------------------------------------------------------

def after(w: A.CypherValue, tail: O.Outcome) -> O.Outcome:
  match tail:
    case O.gives{A.cypher_list{ws}}:
      O.gives{A.cypher_list{w <> ws}}
    case other:
      other

# list(w, ws...) from the first item's outcome and the list of the others
def cons(head: O.Outcome, tail: O.Outcome) -> O.Outcome:
  O.on(head, w => after(w, tail))

# f of a list's items
def on_list(o: O.Outcome, f: List<&2, A.CypherValue> -> O.Outcome) -> O.Outcome:
  match o:
    case O.gives{A.cypher_list{ws}}:
      f(ws)
    case other:
      other

def has_key(+k: String, entries: List<&2, A.CypherMapEntry>) -> Bool:
  match entries:
    case Nil{}:
      False{}
    case A.cypher_map_entry{key, _} <> rest:
      Bool.pick(Bool, String.eq(k, key), True{}, has_key(k, rest))

# a map literal's entries: of a repeated key, only the last one is kept (the
# paper)
def entries_of(items: List<&2, A.CypherMapEntryExpr>, ws: List<&2, A.CypherValue>) -> List<&2, A.CypherMapEntry>:
  match items ws:
    case A.cypher_map_entry_expr{+k, _} <> rest w <> others:
      +later = entries_of(rest, others)
      Bool.pick(List<&2, A.CypherMapEntry>, has_key(k, later), later, A.cypher_map_entry{k, w} <> later)
    case _ _:
      Nil{}

# --- Comprehensions, quantifiers, reduce -------------------------------------------

# the rows of x IN ws: u with x bound to each item
def rows_of(+x: String, ws: List<&2, A.CypherValue>, +u: List<&2, R.CypherBinding>) -> List<&2, List<&2, R.CypherBinding>>:
  match ws:
    case Nil{}:
      Nil{}
    case w <> rest:
      (R.cypher_binding{x, w} <> u) <> rows_of(x, rest, u)

# x IN list: over the rows of a list; null over null (as in Neo4j; the sources
# only have lists); anything else is a TypeError
def over(list: O.Outcome, x: String, u: List<&2, R.CypherBinding>, f: List<&2, List<&2, R.CypherBinding>> -> O.Outcome) -> O.Outcome:
  match list:
    case O.gives{A.cypher_list{ws}}:
      f(rows_of(x, ws, u))
    case O.gives{A.cypher_null{}}:
      O.gives{A.cypher_null{}}
    case O.gives{_}:
      O.type_error()
    case other:
      other

# a comprehension's row: its projection goes first if its WHERE is true; it is
# left out if it is false or null
def kept(cond: O.Outcome, projection: O.Outcome, rest: O.Outcome) -> O.Outcome:
  match cond:
    case O.gives{A.cypher_bool{True{}}}:
      cons(projection, rest)
    case O.gives{A.cypher_bool{False{}}}:
      rest
    case O.gives{A.cypher_null{}}:
      rest
    case O.gives{_}:
      O.type_error()
    case other:
      other

# an absent WHERE is true
def condition(is_written: Bool, o: O.Outcome) -> O.Outcome:
  match is_written:
    case True{}:
      o
    case False{}:
      O.gives{A.cypher_bool{True{}}}

# a predicate's value: true, false or null
def a_truth(v: A.CypherValue) -> O.Outcome:
  match v:
    case A.cypher_bool{b}:
      O.gives{A.cypher_bool{b}}
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case _:
      O.type_error()

def some_true(ts: List<&2, A.CypherValue>) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case A.cypher_bool{True{}} <> _:
      True{}
    case _ <> rest:
      some_true(rest)

def some_false(ts: List<&2, A.CypherValue>) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case A.cypher_bool{False{}} <> _:
      True{}
    case _ <> rest:
      some_false(rest)

def some_null(ts: List<&2, A.CypherValue>) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case A.cypher_null{} <> _:
      True{}
    case _ <> rest:
      some_null(rest)

def two_true(ts: List<&2, A.CypherValue>) -> Bool:
  match ts:
    case Nil{}:
      False{}
    case A.cypher_bool{True{}} <> rest:
      some_true(rest)
    case _ <> rest:
      two_true(rest)

# if first then a, else if second null, else b
def decide(first: Bool, a: Bool, second: Bool, b: Bool) -> A.CypherValue:
  Bool.pick(A.CypherValue, first, A.cypher_bool{a}, Bool.pick(A.CypherValue, second, A.cypher_null{}, A.cypher_bool{b}))

# a quantifier, from the truths of its predicate on the items (Quantifier1 to
# Quantifier12):
#   all:    false if one is false, else null if one is null, else true
#   any:    true if one is true, else null if one is null, else false
#   none:   false if one is true, else null if one is null, else true
#   single: false if two are true, else null if one is null, else whether one is true
def v_quantifier(kind: A.CypherQuantifierKind, +ts: List<&2, A.CypherValue>) -> A.CypherValue:
  match kind:
    case A.quantifier_all{}:
      decide(some_false(ts), False{}, some_null(ts), True{})
    case A.quantifier_any{}:
      decide(some_true(ts), True{}, some_null(ts), False{})
    case A.quantifier_none{}:
      decide(some_true(ts), False{}, some_null(ts), True{})
    case A.quantifier_single{}:
      decide(two_true(ts), False{}, some_null(ts), some_true(ts))

# --- CASE --------------------------------------------------------------------------
# openCypher 9: "The predicates are evaluated in order until a true value is
# found, and the result value is used"; "The expression is calculated, and
# compared in order with the WHEN clauses until a match is found". So a branch
# after the one taken is not read.

# CASE WHEN c THEN t ...: from the value of c, t and what the later branches give
def branch(c: A.CypherValue, t: O.Outcome, rest: O.Outcome) -> O.Outcome:
  match c:
    case A.cypher_bool{True{}}:
      t
    case A.cypher_bool{False{}}:
      rest
    case A.cypher_null{}:
      rest
    case _:
      O.type_error()

# --- Patterns and subqueries ---------------------------------------------------------
# What a pattern matches is Spec.bend's; what a subquery yields is the clauses'
# semantics. Both are a parameter here, ask: the rows it answers, or an error.

def ask_error(error: R.CypherRuntimeError) -> O.Outcome:
  O.fails{R.error_category(error)}

# the pattern of a call whose only argument is one
def pattern_in(args: List<&2, A.CypherExpr>) -> Maybe<&2, A.CypherPattern>:
  match args:
    case [A.expr_pattern{pattern}]:
      Some{pattern}
    case _:
      None{}

# whether there is a row: an existential pattern, EXISTS { }
def v_exists(rows: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>) -> O.Outcome:
  match rows:
    case R.eval_error{error}:
      ask_error(error)
    case R.eval_ok{Nil{}}:
      O.gives{A.cypher_bool{False{}}}
    case R.eval_ok{_ <> _}:
      O.gives{A.cypher_bool{True{}}}

def how_many(rows: List<&2, List<&2, R.CypherBinding>>) -> U32:
  match rows:
    case Nil{}:
      0
    case _ <> rest:
      U32.add(1, how_many(rest))

# the number of rows (below 2^32): COUNT { }
def v_count(rows: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>) -> O.Outcome:
  match rows:
    case R.eval_error{error}:
      ask_error(error)
    case R.eval_ok{list}:
      O.gives{A.cypher_integer{W.W64{0, how_many(list)}}}

# f of the rows
def on_rows(rows: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, f: List<&2, List<&2, R.CypherBinding>> -> O.Outcome) -> O.Outcome:
  match rows:
    case R.eval_error{error}:
      ask_error(error)
    case R.eval_ok{list}:
      f(list)

# the paths of a shortest-path question: a row binds one path
def paths(rows: List<&2, List<&2, R.CypherBinding>>) -> List<&2, A.CypherValue>:
  match rows:
    case (R.cypher_binding{_, path} <> _) <> rest:
      path <> paths(rest)
    case _:
      Nil{}

def first(ws: List<&2, A.CypherValue>) -> A.CypherValue:
  match ws:
    case Nil{}:
      A.cypher_null{}
    case w <> _:
      w

# shortestPath(p): a shortest path, or null; allShortestPaths(p): all of them
# (Neo4j)
def v_shortest(all: Bool, ws: List<&2, A.CypherValue>) -> O.Outcome:
  match all:
    case True{}:
      O.gives{A.cypher_list{ws}}
    case False{}:
      O.gives{first(ws)}

# --- Functions ---------------------------------------------------------------------
# [[f(e1, ..., em)]] = f([[e1]], ..., [[em]]) (the paper), f a function of the
# values. SpecFunctions.bend defines size, head, last, tail, keys, labels, type,
# coalesce, nodes, relationships, length, abs, sign, toBoolean, toLower,
# reverse and toString. The meaning of every other function is still the
# evaluator's own definition (ExprEval.apply_function): id, properties,
# startNode, endNode, toInteger, toFloat, range, sqrt, ceil, floor, round, split,
# substring, toUpper, trim, ltrim, rtrim, left, right, replace, isEmpty, pi, e,
# exp, log, log10, sin, cos, tan, cot, asin, acos, atan, atan2, degrees, radians,
# haversin, all, any, none and single on a list, the map projection, the
# temporal constructors (date, time, localtime, datetime, localdatetime,
# duration, timestamp, and those of their namespaces) and the unknown names; so
# is a call with DISTINCT that is not an aggregation. Aggregating functions and
# rand() are undefined here (see the top).

# f by its own definition, if it has one here
def of_function(distinct: Bool, f: Maybe<&2, SF.Function>, theirs: O.Outcome, args: List<&2, A.CypherValue>) -> O.Outcome:
  match distinct f:
    case False{} Some{g}:
      SF.apply(g, args)
    case _ _:
      theirs

# f of the argument values (lower: the name in lower case; names are
# case-insensitive)
def v_call(+lower: String, name: String, +distinct: Bool, +args: List<&2, A.CypherValue>, db: R.CypherDatabase) -> O.Outcome:
  Bool.pick(
    O.Outcome,
    Bool.or(E.is_aggregate(lower), String.eq(lower, "rand")),
    O.undefined{},
    of_function(distinct, SF.known(lower), O.told(E.apply_function(name, distinct, args, db)), args)
  )

def on_pattern(
  ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  shortest: Maybe<&2, Bool>,
  p: A.CypherPattern,
  +name: String,
  distinct: Bool,
  +db: R.CypherDatabase,
  +u: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> O.Outcome:
  match shortest:
    case Some{+all}:
      on_rows(ask(db, params, E.ask_shortest{all, p}, u), rows => v_shortest(all, paths(rows)))
    case None{}:
      O.on(v_exists(ask(db, params, E.ask_pattern{p}, u)), v => v_call(String.to_lower(name), name, distinct, [v], db))

# a call: shortestPath or allShortestPaths of a pattern, or (the static rules
# allow no other) f of whether the pattern has a match; else f of the values of
# its arguments, args
def call_of(
  ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  pattern: Maybe<&2, A.CypherPattern>,
  +name: String,
  distinct: Bool,
  +db: R.CypherDatabase,
  +u: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>,
  args: O.Outcome
) -> O.Outcome:
  match pattern:
    case None{}:
      on_list(args, ws => v_call(String.to_lower(name), name, distinct, ws, db))
    case Some{p}:
      on_pattern(~ask, E.shortest_kind(String.to_lower(name)), p, name, distinct, db, u, params)

# --- [[e]]_{G,u} -------------------------------------------------------------------

# m: the expression; None{}, one that is absent, gives null (a CASE without
# ELSE, openCypher 9).
# part: 1n for what the expression gives. 0n for the list of what its parts give:
# of the items of a list literal, the arguments of a call, the values of a map
# literal, or of a comprehension's or a quantifier's body in each of the rows
# (for a reduce, its value after them, from its value so_far before them).
def meaning_of(
  ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  m: Maybe<&2, A.CypherExpr>,
  +part: Nat,
  rows: List<&2, List<&2, R.CypherBinding>>,
  so_far: A.CypherValue,
  +db: R.CypherDatabase,
  +u: List<&2, R.CypherBinding>,
  +params: List<&2, R.CypherBinding>
) -> O.Outcome:
  match m part rows:
    case None{} _ _:
      O.gives{A.cypher_null{}}
    case Some{A.expr_literal{value}} _ _:
      O.gives{value}
    # a name that is not in the row is an UndefinedVariable, refused before running
    case Some{A.expr_variable{name}} _ _:
      given(record_get(name, u), "SyntaxError")
    # ParameterMissing: Call1 [3] and its like
    case Some{A.expr_parameter{name}} _ _:
      given(record_get(name, params), "ParameterMissing")

    # operators
    case Some{A.expr_unary{op, arg}} _ _:
      O.on(meaning_of(~ask, Some{arg}, 1n, Nil{}, A.cypher_null{}, db, u, params), v => v_unary(op, v))
    case Some{A.expr_binary{op, left, right}} _ _:
      O.on(meaning_of(~ask, Some{left}, 1n, Nil{}, A.cypher_null{}, db, u, params), a => v_binary(op, a, meaning_of(~ask, Some{right}, 1n, Nil{}, A.cypher_null{}, db, u, params)))
    case Some{A.expr_property{base, k}} _ _:
      O.on(meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), v => v_key(v, k))
    case Some{A.expr_label_test{base, label}} _ _:
      O.on(meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), v => v_label(v, label))
    case Some{A.expr_index{base, index}} _ _:
      O.on(meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), v => O.on(meaning_of(~ask, Some{index}, 1n, Nil{}, A.cypher_null{}, db, u, params), i => v_element(v, i)))
    case Some{A.expr_slice{base, +start, +stop, step}} _ _:
      stepless(
        written(step),
        O.on(meaning_of(~ask, Some{base}, 1n, Nil{}, A.cypher_null{}, db, u, params), v => on_bound(written(start), meaning_of(~ask, start, 1n, Nil{}, A.cypher_null{}, db, u, params), i => on_bound(written(stop), meaning_of(~ask, stop, 1n, Nil{}, A.cypher_null{}, db, u, params), j => FI.v_slice(v, i, j))))
      )

    # list and map literals, calls
    case Some{A.expr_list{Nil{}}} 0n _:
      O.gives{A.cypher_list{Nil{}}}
    case Some{A.expr_list{item <> rest}} 0n _:
      cons(meaning_of(~ask, Some{item}, 1n, Nil{}, A.cypher_null{}, db, u, params), meaning_of(~ask, Some{A.expr_list{rest}}, 0n, Nil{}, A.cypher_null{}, db, u, params))
    case Some{A.expr_list{items}} 1n+p _:
      meaning_of(~ask, Some{A.expr_list{items}}, p, Nil{}, A.cypher_null{}, db, u, params)
    case Some{A.expr_map{Nil{}}} 0n _:
      O.gives{A.cypher_list{Nil{}}}
    case Some{A.expr_map{A.cypher_map_entry_expr{_, item} <> rest}} 0n _:
      cons(meaning_of(~ask, Some{item}, 1n, Nil{}, A.cypher_null{}, db, u, params), meaning_of(~ask, Some{A.expr_map{rest}}, 0n, Nil{}, A.cypher_null{}, db, u, params))
    case Some{A.expr_map{+items}} 1n+p _:
      on_list(meaning_of(~ask, Some{A.expr_map{items}}, p, Nil{}, A.cypher_null{}, db, u, params), ws => O.gives{A.cypher_map{entries_of(items, ws)}})
    case Some{A.expr_function{_, Nil{}, _}} 0n _:
      O.gives{A.cypher_list{Nil{}}}
    case Some{A.expr_function{name, item <> rest, distinct}} 0n _:
      cons(meaning_of(~ask, Some{item}, 1n, Nil{}, A.cypher_null{}, db, u, params), meaning_of(~ask, Some{A.expr_function{name, rest, distinct}}, 0n, Nil{}, A.cypher_null{}, db, u, params))
    case Some{A.expr_function{+name, +args, +distinct}} 1n+p _:
      call_of(~ask, pattern_in(args), name, distinct, db, u, params, meaning_of(~ask, Some{A.expr_function{name, args, distinct}}, p, Nil{}, A.cypher_null{}, db, u, params))

    # [x IN list WHERE c | p]: p, in order, of the items whose c is true (List12)
    case Some{A.expr_list_comprehension{_, _, _, _}} 0n Nil{}:
      O.gives{A.cypher_list{Nil{}}}
    case Some{A.expr_list_comprehension{x, list, +cond, +projection}} 0n +row <> rest:
      kept(condition(written(cond), meaning_of(~ask, cond, 1n, Nil{}, A.cypher_null{}, db, row, params)), meaning_of(~ask, Some{projection}, 1n, Nil{}, A.cypher_null{}, db, row, params), meaning_of(~ask, Some{A.expr_list_comprehension{x, list, cond, projection}}, 0n, rest, A.cypher_null{}, db, u, params))
    case Some{A.expr_list_comprehension{+x, +list, cond, projection}} 1n+p _:
      over(meaning_of(~ask, Some{list}, 1n, Nil{}, A.cypher_null{}, db, u, params), x, u, each => meaning_of(~ask, Some{A.expr_list_comprehension{x, list, cond, projection}}, p, each, A.cypher_null{}, db, u, params))
    # [pattern WHERE c | p]: the same, over the pattern's matches (Pattern2)
    case Some{A.expr_pattern_comprehension{_, _, _, _}} 0n Nil{}:
      O.gives{A.cypher_list{Nil{}}}
    case Some{A.expr_pattern_comprehension{x, pattern, +cond, +projection}} 0n +row <> rest:
      kept(condition(written(cond), meaning_of(~ask, cond, 1n, Nil{}, A.cypher_null{}, db, row, params)), meaning_of(~ask, Some{projection}, 1n, Nil{}, A.cypher_null{}, db, row, params), meaning_of(~ask, Some{A.expr_pattern_comprehension{x, pattern, cond, projection}}, 0n, rest, A.cypher_null{}, db, u, params))
    case Some{A.expr_pattern_comprehension{x, +pattern, cond, projection}} 1n+p _:
      on_rows(ask(db, params, E.ask_pattern{pattern}, u), each => meaning_of(~ask, Some{A.expr_pattern_comprehension{x, pattern, cond, projection}}, p, each, A.cypher_null{}, db, u, params))
    # all(x IN list WHERE c), any, none, single
    case Some{A.expr_quantifier{_, _, _, _}} 0n Nil{}:
      O.gives{A.cypher_list{Nil{}}}
    case Some{A.expr_quantifier{kind, x, list, +cond}} 0n row <> rest:
      cons(O.on(meaning_of(~ask, Some{cond}, 1n, Nil{}, A.cypher_null{}, db, row, params), a_truth), meaning_of(~ask, Some{A.expr_quantifier{kind, x, list, cond}}, 0n, rest, A.cypher_null{}, db, u, params))
    case Some{A.expr_quantifier{+kind, +x, +list, cond}} 1n+p _:
      over(meaning_of(~ask, Some{list}, 1n, Nil{}, A.cypher_null{}, db, u, params), x, u, each => on_list(meaning_of(~ask, Some{A.expr_quantifier{kind, x, list, cond}}, p, each, A.cypher_null{}, db, u, params), ts => O.gives{v_quantifier(kind, ts)}))
    # reduce(a = init, x IN list | e): e's value for the last item, where a is its
    # value for the item before, and init's for the first (openCypher 9, "reduce()")
    case Some{A.expr_reduce{_, _, _, _, _}} 0n Nil{}:
      O.gives{so_far}
    case Some{A.expr_reduce{+a, init, x, list, +e}} 0n row <> rest:
      O.on(meaning_of(~ask, Some{e}, 1n, Nil{}, A.cypher_null{}, db, R.cypher_binding{a, so_far} <> row, params), next => meaning_of(~ask, Some{A.expr_reduce{a, init, x, list, e}}, 0n, rest, next, db, u, params))
    case Some{A.expr_reduce{a, +init, +x, +list, e}} 1n+p _:
      O.on(meaning_of(~ask, Some{init}, 1n, Nil{}, A.cypher_null{}, db, u, params), start => over(meaning_of(~ask, Some{list}, 1n, Nil{}, A.cypher_null{}, db, u, params), x, u, each => meaning_of(~ask, Some{A.expr_reduce{a, init, x, list, e}}, p, each, start, db, u, params)))

    # CASE e WHEN w THEN t ...: the first branch whose w equals e (=, which must
    # be true). CASE WHEN c THEN t ...: the first whose c is true
    case Some{A.expr_case{None{}, Nil{}, fallback}} _ _:
      meaning_of(~ask, fallback, 1n, Nil{}, A.cypher_null{}, db, u, params)
    case Some{A.expr_case{None{}, A.cypher_case_branch{_, when, then} <> rest, fallback}} _ _:
      O.on(meaning_of(~ask, Some{when}, 1n, Nil{}, A.cypher_null{}, db, u, params), c => branch(c, meaning_of(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, db, u, params), meaning_of(~ask, Some{A.expr_case{None{}, rest, fallback}}, 1n, Nil{}, A.cypher_null{}, db, u, params)))
    case Some{A.expr_case{Some{input}, Nil{}, fallback}} _ _:
      O.on(meaning_of(~ask, Some{input}, 1n, Nil{}, A.cypher_null{}, db, u, params), _ => meaning_of(~ask, fallback, 1n, Nil{}, A.cypher_null{}, db, u, params))
    case Some{A.expr_case{Some{+input}, A.cypher_case_branch{_, when, then} <> rest, fallback}} _ _:
      O.on(
        meaning_of(~ask, Some{input}, 1n, Nil{}, A.cypher_null{}, db, u, params),
        v => O.on(
          meaning_of(~ask, Some{when}, 1n, Nil{}, A.cypher_null{}, db, u, params),
          w => O.on(FQ.v_eq(v, w), c => branch(c, meaning_of(~ask, Some{then}, 1n, Nil{}, A.cypher_null{}, db, u, params), meaning_of(~ask, Some{A.expr_case{Some{input}, rest, fallback}}, 1n, Nil{}, A.cypher_null{}, db, u, params)))
        )
      )

    # a pattern: whether it has a match, as exists(pattern) (Pattern1). Where one
    # may stand is a rule checked before running
    case Some{A.expr_pattern{pattern}} _ _:
      v_exists(ask(db, params, E.ask_pattern{pattern}, u))
    case Some{A.expr_exists{pattern}} _ _:
      v_exists(ask(db, params, E.ask_pattern{pattern}, u))
    # EXISTS { }: whether it yields a row (ExistentialSubquery1 to 3); COUNT { }: how many (Neo4j)
    case Some{A.expr_exists_subquery{tokens}} _ _:
      v_exists(ask(db, params, E.ask_exists{tokens}, u))
    case Some{A.expr_count_subquery{tokens}} _ _:
      v_count(ask(db, params, E.ask_count{tokens}, u))

    # what only a projection gives a value
    case Some{A.expr_count_star{}} _ _:
      O.undefined{}
    case Some{A.expr_star{}} _ _:
      O.undefined{}
    case Some{A.expr_all{}} _ _:
      O.undefined{}

# what an expression gives in the row u of the graph db
def meaning(
  ~ask: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  e: A.CypherExpr,
  db: R.CypherDatabase,
  u: List<&2, R.CypherBinding>,
  params: List<&2, R.CypherBinding>
) -> O.Outcome:
  meaning_of(~ask, Some{e}, 1n, Nil{}, A.cypher_null{}, db, u, params)

# --- For the clauses' semantics (Spec.bend) --------------------------------------------
# With the matcher's answer to patterns, and no subqueries

def meaning_here(e: A.CypherExpr, db: R.CypherDatabase, u: List<&2, R.CypherBinding>, params: List<&2, R.CypherBinding>) -> O.Outcome:
  meaning(~(+d => +p => a => +r => PX.ask_rows(d, p, a, r, q => PX.no_subquery_hook(d, p, q, r))), e, db, u, params)

# the value, where the expression has one
def value(e: A.CypherExpr, db: R.CypherDatabase, u: List<&2, R.CypherBinding>, params: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  O.value_of(meaning_here(e, db, u, params))

# a condition's truth value, true, false or null
def truth(e: A.CypherExpr, db: R.CypherDatabase, u: List<&2, R.CypherBinding>, params: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  O.value_of(O.on(meaning_here(e, db, u, params), a_truth))
