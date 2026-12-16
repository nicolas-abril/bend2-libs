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
# (FormalIndex.bend), explicit lists, explicit maps with distinct keys, and e.k.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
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

# map((k, w), pairs...), where k is not a key of the other pairs (the rule
# for distinct keys; a repeated key keeps its last occurrence in the paper,
# and is left undefined here)
def v_put(+k: String, value: Maybe<&2, A.CypherValue>, tail: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match value tail:
    case Some{w} Some{A.cypher_map{+pairs}}:
      Bool.pick(Maybe<&2, A.CypherValue>, pairs_has(k, pairs), None{}, Some{A.cypher_map{A.cypher_map_entry{k, w} <> pairs}})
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

# args: False for [[e]]; True, on a function call, for the list of its
# arguments' values (the call's own value is f of that list)
def sem_go(e: A.CypherExpr, args_only: Bool, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match e:
    case A.expr_literal{value}:
      Some{value}
    case A.expr_variable{name}:
      record_get(name, u)
    case A.expr_unary{op, arg}:
      match op:
        case A.unary_not{}:
          on1(sem_go(arg, False{}, db, u), v_not)
        case _:
          None{}
    case A.expr_binary{op, left, right}:
      match op:
        case A.binary_or{}:
          on2(v_or, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_and{}:
          on2(v_and, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_xor{}:
          on2(v_xor, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_eq{}:
          on2(FQ.v_eq, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_neq{}:
          on2(FQ.v_neq, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_in{}:
          in_of(sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_lt{}:
          on2(FO.v_lt, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_le{}:
          on2(FO.v_le, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_gt{}:
          on2(FO.v_gt, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_ge{}:
          on2(FO.v_ge, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_starts_with{}:
          on2(FS.v_starts_with, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_ends_with{}:
          on2(FS.v_ends_with, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_contains{}:
          on2(FS.v_contains, sem_go(left, False{}, db, u), sem_go(right, False{}, db, u))
        case A.binary_is_null{}:
          on1(sem_go(left, False{}, db, u), v => v_is_null(False{}, v))
        case A.binary_is_not_null{}:
          on1(sem_go(left, False{}, db, u), v => v_is_null(True{}, v))
        case _:
          None{}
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
              v_cons(sem_go(item, False{}, db, u), sem_go(A.expr_function{name, rest, distinct}, True{}, db, u))
            case False{}:
              fn_of(name, distinct, db, v_cons(sem_go(item, False{}, db, u), sem_go(A.expr_function{name, rest, distinct}, True{}, db, u)))
    case A.expr_index{base, index}:
      on2(FI.v_index, sem_go(base, False{}, db, u), sem_go(index, False{}, db, u))
    # a slice with a step has no rule in the paper
    case A.expr_slice{base, start, stop, step}:
      match start:
        case None{}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  sl(sem_go(base, False{}, db, u), Some{None{}}, Some{None{}})
                case Some{x}:
                  None{}
            case Some{et}:
              match step:
                case None{}:
                  sl(sem_go(base, False{}, db, u), Some{None{}}, int_of(sem_go(et, False{}, db, u)))
                case Some{x}:
                  None{}
        case Some{es}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  sl(sem_go(base, False{}, db, u), int_of(sem_go(es, False{}, db, u)), Some{None{}})
                case Some{x}:
                  None{}
            case Some{et}:
              match step:
                case None{}:
                  sl(sem_go(base, False{}, db, u), int_of(sem_go(es, False{}, db, u)), int_of(sem_go(et, False{}, db, u)))
                case Some{x}:
                  None{}
    case A.expr_property{base, name}:
      on1(sem_go(base, False{}, db, u), v => v_key(v, name))
    case A.expr_list{items}:
      match items:
        case Nil{}:
          Some{A.cypher_list{Nil{}}}
        case item <> rest:
          v_cons(sem_go(item, False{}, db, u), sem_go(A.expr_list{rest}, False{}, db, u))
    case A.expr_map{items}:
      match items:
        case Nil{}:
          Some{A.cypher_map{Nil{}}}
        case A.cypher_map_entry_expr{key, value} <> rest:
          v_put(key, sem_go(value, False{}, db, u), sem_go(A.expr_map{rest}, False{}, db, u))
    case _:
      None{}

def sem(e: A.CypherExpr, db: R.CypherDatabase, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  sem_go(e, False{}, db, u)
