# The semantics of Cypher expressions, written from the definition and not
# from the evaluator: "Formal Semantics of the Language Cypher" (Francis et
# al., arXiv:1802.09984v2, version 1.1), section 6.1. sem(e, db, u) is the paper's
# [[e]]_{G,u}: the value of the expression e under the record u.
#
# The paper defines an expression's value only where its rules apply (NOT of
# a number has none), so sem answers a Maybe: None{} is "the paper says
# nothing", never an error. FormalLaws.bend states that the evaluator returns
# every value this file defines.
#
# Covered so far: values, variables, functions, NOT, OR, AND, XOR, IS NULL,
# IS NOT NULL, STARTS WITH, ENDS WITH, CONTAINS (FormalStrings.bend), =, <>, IN (FormalEq.bend), <, <=, >, >= on
# integers and on strings (FormalOrder.bend), e[e'] and slices
# (FormalIndex.bend), explicit lists, explicit maps, and e.k. Not in the
# paper: CASE without an input, and patterns, which have a truth and no value
# (value and truth, at the end; their laws are in FormalPatternLaws.bend).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternEval.bend as PE
import ./FormalStrings.bend as FS
import ./FormalOrder.bend as FO
import ./FormalIndex.bend as FI
import ./FormalEq.bend as FQ
import ./Word64.bend as W

# u(a): the value the record gives the name, the first binding of it
def record_get(+name: String, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match u:
    case Nil{}:
      None{}
    case R.cypher_binding{key, value} <> rest:
      Bool.pick(Maybe<&2, A.CypherValue>, String.eq(name, key), Some{value}, record_get(name, rest))

# --- Logic (the truth tables of section 6.1) -------------------------------

def v_not(v: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match v:
    case A.cypher_bool{value}:
      Some{A.cypher_bool{Bool.not(value)}}
    case A.cypher_null{}:
      Some{A.cypher_null{}}
    case _:
      None{}

# true if either is true; false if both are false; null otherwise
def v_or(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match a b:
    case A.cypher_bool{True{}} A.cypher_bool{_}:
      Some{A.cypher_bool{True{}}}
    case A.cypher_bool{True{}} A.cypher_null{}:
      Some{A.cypher_bool{True{}}}
    case A.cypher_bool{False{}} A.cypher_bool{y}:
      Some{A.cypher_bool{y}}
    case A.cypher_bool{False{}} A.cypher_null{}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_bool{True{}}:
      Some{A.cypher_bool{True{}}}
    case A.cypher_null{} A.cypher_bool{False{}}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_null{}:
      Some{A.cypher_null{}}
    case _ _:
      None{}

# true if both are true; false if either is false; null otherwise
def v_and(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match a b:
    case A.cypher_bool{False{}} A.cypher_bool{_}:
      Some{A.cypher_bool{False{}}}
    case A.cypher_bool{False{}} A.cypher_null{}:
      Some{A.cypher_bool{False{}}}
    case A.cypher_bool{True{}} A.cypher_bool{y}:
      Some{A.cypher_bool{y}}
    case A.cypher_bool{True{}} A.cypher_null{}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_bool{False{}}:
      Some{A.cypher_bool{False{}}}
    case A.cypher_null{} A.cypher_bool{True{}}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_null{}:
      Some{A.cypher_null{}}
    case _ _:
      None{}

# null if either is null; false if they are the same; true otherwise
def v_xor(a: A.CypherValue, b: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match a b:
    case A.cypher_bool{True{}} A.cypher_bool{y}:
      Some{A.cypher_bool{Bool.not(y)}}
    case A.cypher_bool{False{}} A.cypher_bool{y}:
      Some{A.cypher_bool{y}}
    case A.cypher_bool{_} A.cypher_null{}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_bool{_}:
      Some{A.cypher_null{}}
    case A.cypher_null{} A.cypher_null{}:
      Some{A.cypher_null{}}
    case _ _:
      None{}

# e IS NULL (negate: e IS NOT NULL), defined on every value
def v_is_null(negate: Bool, v: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match v:
    case A.cypher_null{}:
      Some{A.cypher_bool{Bool.not(negate)}}
    case _:
      Some{A.cypher_bool{negate}}

# --- Maps and lists -----------------------------------------------------------

# the value of key k among a map's pairs: w_i where k = k_i, null where no
# pair has the key
def pairs_get(+k: String, pairs: List<&2, A.CypherMapEntry>) -> A.CypherValue:
  match pairs:
    case Nil{}:
      A.cypher_null{}
    case A.cypher_map_entry{key, value} <> rest:
      Bool.pick(A.CypherValue, String.eq(k, key), value, pairs_get(k, rest))

# e.k where e is a map, null, a node or a relationship. The paper's iota(n, k)
# reads the graph; here a node or relationship value carries its properties as
# they were when it was read, and iota is read from the value (that those are
# the graph's is a fact about the clauses, not about expressions). An entity
# deleted since (its id is marked "deleted:") has no properties to read.
def v_key(v: A.CypherValue, +k: String) -> Maybe<&2, A.CypherValue>:
  match v:
    case A.cypher_map{pairs}:
      Some{pairs_get(k, pairs)}
    case A.cypher_node{A.cypher_node_value{id, labels, properties}}:
      Bool.pick(Maybe<&2, A.CypherValue>, String.starts_with(id, "deleted:"), None{}, Some{pairs_get(k, properties)})
    case A.cypher_relationship{A.cypher_relationship_value{id, kind, start, end, properties}}:
      Bool.pick(Maybe<&2, A.CypherValue>, String.starts_with(id, "deleted:"), None{}, Some{pairs_get(k, properties)})
    case A.cypher_null{}:
      Some{A.cypher_null{}}
    case _:
      None{}

def pairs_has(+k: String, pairs: List<&2, A.CypherMapEntry>) -> Bool:
  match pairs:
    case Nil{}:
      False{}
    case A.cypher_map_entry{key, value} <> rest:
      Bool.pick(Bool, String.eq(k, key), True{}, pairs_has(k, rest))

# list(w, ws...) from the value w of the first expression and the list of
# the others
def v_cons(head: Maybe<&2, A.CypherValue>, tail: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match head tail:
    case Some{w} Some{A.cypher_list{ws}}:
      Some{A.cypher_list{w <> ws}}
    case _ _:
      None{}

# map((k, w), pairs...) where pairs are the later pairs, already kept: only
# the last occurrence of a repeated key is kept, so a key the later pairs have
# drops this one
def v_put(+k: String, value: Maybe<&2, A.CypherValue>, tail: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match value tail:
    case Some{w} Some{A.cypher_map{+pairs}}:
      Bool.pick(Maybe<&2, A.CypherValue>, pairs_has(k, pairs), Some{A.cypher_map{pairs}}, Some{A.cypher_map{A.cypher_map_entry{k, w} <> pairs}})
    case _ _:
      None{}

# --- [[e]]_{G,u} -----------------------------------------------------------------

def on1(m: Maybe<&2, A.CypherValue>, f: A.CypherValue -> Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      f(v)

# e' IN e, of the two values (on2 with v_in, which uses its first value twice)
def in_of(a: Maybe<&2, A.CypherValue>, b: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match a b:
    case Some{+x} Some{y}:
      FQ.v_in(x, y)
    case _ _:
      None{}

def on2(
  f: A.CypherValue -> A.CypherValue -> Maybe<&2, A.CypherValue>,
  a: Maybe<&2, A.CypherValue>,
  b: Maybe<&2, A.CypherValue>
) -> Maybe<&2, A.CypherValue>:
  match a b:
    case Some{x} Some{y}:
      f(x, y)
    case _ _:
      None{}

# --- Functions ---------------------------------------------------------------------
# [[f(e1, ..., em)]] = f([[e1]], ..., [[em]]) for f in F, a function from values
# to values. The paper leaves F open: here F is the evaluator's own table of
# functions (E.apply_function, which also reads the graph), so this rule says
# only that the arguments are evaluated, in order, and f applied to their
# values. rand() is not a function of its arguments, so it has no value here.

def fn_result(r: R.CypherEval<A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match r:
    case R.eval_ok{v}:
      Some{v}
    case R.eval_error{error}:
      None{}

# f applied to the list of the arguments' values
def fn_apply(+name: String, +distinct: Bool, w: A.CypherValue, +db: R.CypherDatabase) -> Maybe<&2, A.CypherValue>:
  match w:
    case A.cypher_list{+ws}:
      Bool.pick(Maybe<&2, A.CypherValue>, E.is_rand_call(name, ws), None{}, fn_result(E.apply_function(name, distinct, ws, db)))
    case _:
      None{}

def fn_of(+name: String, +distinct: Bool, +db: R.CypherDatabase, s: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match s:
    case None{}:
      None{}
    case Some{w}:
      fn_apply(name, distinct, w, db)

# --- Slices --------------------------------------------------------------------
# A bound of e[e1..e2]: the integer its expression evaluates to (None{} where
# it evaluates to anything else: the paper assumes integers).
def int_of(m: Maybe<&2, A.CypherValue>) -> Maybe<&2, Maybe<&2, W.W64>>:
  match m:
    case None{}:
      None{}
    case Some{v}:
      match v:
        case A.cypher_integer{n}:
          Some{Some{n}}
        case _:
          None{}

# the slice of the base's value between two bounds, each an integer or
# omitted (Some{None{}}): e[e1..] is e[e1..m] and e[..e2] is e[0..e2]
def sl(sb: Maybe<&2, A.CypherValue>, s: Maybe<&2, Maybe<&2, W.W64>>, t: Maybe<&2, Maybe<&2, W.W64>>) -> Maybe<&2, A.CypherValue>:
  match sb:
    case None{}:
      None{}
    case Some{b}:
      match s:
        case None{}:
          None{}
        case Some{start}:
          match t:
            case None{}:
              None{}
            case Some{stop}:
              FI.v_slice(b, start, stop)

# --- Truth: patterns and CASE ----------------------------------------------------
# A pattern (a)-->(b) is a proposition, not a value (the paper's expressions
# have none; this is the grammar's <boolean primary> ::= <pattern expression> |
# <predicate>). So there are two judgments on an expression e: its value V(e),
# which a pattern does not have, and its truth T(e), read where a condition is
# tested (a WHERE, an operand of NOT, AND, OR or XOR, a WHEN):
#   T(pattern) is true if it has a match in (G, u), else false, never null
#   T(e) = V(e) for any other e
#   V(NOT e) = not T(e), V(a AND b) = T(a) and T(b), and so for OR and XOR
#   V(exists(pattern)) = T(pattern)
# "Has a match" is the pattern matcher's answer (PatternEval.match_pattern):
# matching itself is not formalized. pats: the parameters patterns are matched
# with, or None{} for the paper's semantics, where patterns have no meaning.

def has_match_in(matches: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>) -> Maybe<&2, A.CypherValue>:
  match matches:
    case R.eval_error{error}:
      None{}
    case R.eval_ok{rows}:
      match rows:
        case Nil{}:
          Some{A.cypher_bool{False{}}}
        case row <> rest:
          Some{A.cypher_bool{True{}}}

def has_match(pattern: A.CypherPattern, db: R.CypherDatabase, u: List<&2, R.CypherBinding>, pats: Maybe<&2, List<&2, R.CypherBinding>>) -> Maybe<&2, A.CypherValue>:
  match pats:
    case None{}:
      None{}
    case Some{params}:
      has_match_in(PE.match_pattern(pattern, db, u, params))

# T(e), given V(e)
def truth_of(pats: Maybe<&2, List<&2, R.CypherBinding>>, e: A.CypherExpr, value: Maybe<&2, A.CypherValue>, db: R.CypherDatabase, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match pats:
    case None{}:
      value
    case Some{params}:
      match e:
        case A.expr_pattern{pattern}:
          has_match_in(PE.match_pattern(pattern, db, u, params))
        case _:
          value

# what AND, OR and XOR read of an operand is its truth, every other operator
# its value
def is_logic(op: A.CypherBinaryOp) -> Bool:
  match op:
    case A.binary_or{}:
      True{}
    case A.binary_and{}:
      True{}
    case A.binary_xor{}:
      True{}
    case _:
      False{}

def operand_of(pats: Maybe<&2, List<&2, R.CypherBinding>>, logic: Bool, e: A.CypherExpr, value: Maybe<&2, A.CypherValue>, db: R.CypherDatabase, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match pats:
    case None{}:
      value
    case Some{params}:
      match logic:
        case True{}:
          truth_of(Some{params}, e, value, db, u)
        case False{}:
          value

# IS NULL has one operand: the tree's second one is a filler, unread but
# required to have a value
def only_first(a: Maybe<&2, A.CypherValue>, b: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match b:
    case None{}:
      None{}
    case Some{filler}:
      a

# a binary operator on what it reads of its two operands
def binary_of(op: A.CypherBinaryOp, a: Maybe<&2, A.CypherValue>, b: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match op:
    case A.binary_or{}:
      on2(v_or, a, b)
    case A.binary_and{}:
      on2(v_and, a, b)
    case A.binary_xor{}:
      on2(v_xor, a, b)
    case A.binary_eq{}:
      on2(FQ.v_eq, a, b)
    case A.binary_neq{}:
      on2(FQ.v_neq, a, b)
    case A.binary_in{}:
      in_of(a, b)
    case A.binary_lt{}:
      on2(FO.v_lt, a, b)
    case A.binary_le{}:
      on2(FO.v_le, a, b)
    case A.binary_gt{}:
      on2(FO.v_gt, a, b)
    case A.binary_ge{}:
      on2(FO.v_ge, a, b)
    case A.binary_starts_with{}:
      on2(FS.v_starts_with, a, b)
    case A.binary_ends_with{}:
      on2(FS.v_ends_with, a, b)
    case A.binary_contains{}:
      on2(FS.v_contains, a, b)
    case A.binary_is_null{}:
      on1(only_first(a, b), v => v_is_null(False{}, v))
    case A.binary_is_not_null{}:
      on1(only_first(a, b), v => v_is_null(True{}, v))
    case _:
      None{}

# CASE WHEN c THEN t ... ELSE f END (openCypher 9; the paper has no CASE): from
# T(c), the value of t and the value of the CASE left without this branch. The
# first branch whose condition is true gives the value. It is defined only
# where every part has a value: the evaluator looks a pattern up even in a
# branch that is not taken, so an error there is an error of the CASE.
def case_of(c: Maybe<&2, A.CypherValue>, t: Maybe<&2, A.CypherValue>, rest: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match c t rest:
    case Some{A.cypher_bool{True{}}} Some{value} Some{_}:
      Some{value}
    case Some{A.cypher_bool{False{}}} Some{_} Some{value}:
      Some{value}
    case Some{A.cypher_null{}} Some{_} Some{value}:
      Some{value}
    case _ _ _:
      None{}

# --- [[e]]_{G,u} of every expression ------------------------------------------------

# args_only: False for [[e]]; True, on a function call, for the list of its
# arguments' values (the call's own value is f of that list)
def sem_go(e: A.CypherExpr, args_only: Bool, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +pats: Maybe<&2, List<&2, R.CypherBinding>>) -> Maybe<&2, A.CypherValue>:
  match e:
    case A.expr_literal{value}:
      Some{value}
    case A.expr_variable{name}:
      record_get(name, u)
    case A.expr_unary{op, +arg}:
      match op:
        case A.unary_not{}:
          on1(truth_of(pats, arg, sem_go(arg, False{}, db, u, pats), db, u), v_not)
        case _:
          None{}
    case A.expr_binary{+op, +left, +right}:
      binary_of(op, operand_of(pats, is_logic(op), left, sem_go(left, False{}, db, u, pats), db, u), operand_of(pats, is_logic(op), right, sem_go(right, False{}, db, u, pats), db, u))
    case A.expr_function{+name, args, +distinct}:
      match args:
        case Nil{}:
          match args_only:
            case True{}:
              Some{A.cypher_list{Nil{}}}
            case False{}:
              fn_of(name, distinct, db, Some{A.cypher_list{Nil{}}})
        case item <> rest:
          match args_only:
            case True{}:
              v_cons(sem_go(item, False{}, db, u, pats), sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, pats))
            case False{}:
              fn_of(name, distinct, db, v_cons(sem_go(item, False{}, db, u, pats), sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, pats)))
    case A.expr_index{base, index}:
      on2(FI.v_index, sem_go(base, False{}, db, u, pats), sem_go(index, False{}, db, u, pats))
    # a slice with a step has no rule in the paper
    case A.expr_slice{base, start, stop, step}:
      match start:
        case None{}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  sl(sem_go(base, False{}, db, u, pats), Some{None{}}, Some{None{}})
                case Some{x}:
                  None{}
            case Some{et}:
              match step:
                case None{}:
                  sl(sem_go(base, False{}, db, u, pats), Some{None{}}, int_of(sem_go(et, False{}, db, u, pats)))
                case Some{x}:
                  None{}
        case Some{es}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  sl(sem_go(base, False{}, db, u, pats), int_of(sem_go(es, False{}, db, u, pats)), Some{None{}})
                case Some{x}:
                  None{}
            case Some{et}:
              match step:
                case None{}:
                  sl(sem_go(base, False{}, db, u, pats), int_of(sem_go(es, False{}, db, u, pats)), int_of(sem_go(et, False{}, db, u, pats)))
                case Some{x}:
                  None{}
    case A.expr_property{base, name}:
      on1(sem_go(base, False{}, db, u, pats), v => v_key(v, name))
    case A.expr_list{items}:
      match items:
        case Nil{}:
          Some{A.cypher_list{Nil{}}}
        case item <> rest:
          v_cons(sem_go(item, False{}, db, u, pats), sem_go(A.expr_list{rest}, False{}, db, u, pats))
    case A.expr_map{items}:
      match items:
        case Nil{}:
          Some{A.cypher_map{Nil{}}}
        case A.cypher_map_entry_expr{key, value} <> rest:
          v_put(key, sem_go(value, False{}, db, u, pats), sem_go(A.expr_map{rest}, False{}, db, u, pats))
    case A.expr_exists{pattern}:
      has_match(pattern, db, u, pats)
    case A.expr_case{input, branches, +fallback}:
      match input:
        case Some{x}:
          None{}
        case None{}:
          match branches:
            case Nil{}:
              match fallback:
                case None{}:
                  Some{A.cypher_null{}}
                case Some{other}:
                  sem_go(other, False{}, db, u, pats)
            # (a branch carries a copy of the CASE's input)
            case A.cypher_case_branch{copy, +when, then} <> rest:
              match copy:
                case Some{x}:
                  None{}
                case None{}:
                  case_of(
                    truth_of(pats, when, sem_go(when, False{}, db, u, pats), db, u),
                    sem_go(then, False{}, db, u, pats),
                    sem_go(A.expr_case{None{}, rest, fallback}, False{}, db, u, pats)
                  )
    # a pattern has no value, only a truth; of the rest nothing is said
    case _:
      None{}

def sem(e: A.CypherExpr, db: R.CypherDatabase, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  sem_go(e, False{}, db, u, None{})

# V(e) and T(e) with patterns
def value(e: A.CypherExpr, db: R.CypherDatabase, u: List<&2, R.CypherBinding>, params: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  sem_go(e, False{}, db, u, Some{params})

# a truth value is true, false or null
def v_truth(v: A.CypherValue) -> Maybe<&2, A.CypherValue>:
  match v:
    case A.cypher_bool{b}:
      Some{A.cypher_bool{b}}
    case A.cypher_null{}:
      Some{A.cypher_null{}}
    case _:
      None{}

def truth(+e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  on1(truth_of(Some{params}, e, value(e, db, u, params), db, u), v_truth)

# a's value where it has one, else b's: b == either(a, b) says b has every
# value a has
def either(a: Maybe<&2, A.CypherValue>, b: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match a:
    case None{}:
      b
    case Some{v}:
      Some{v}
