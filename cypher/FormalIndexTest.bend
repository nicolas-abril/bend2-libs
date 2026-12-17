# FormalIndex.bend's semantics of e[e'] and of slices against the evaluator
# and against the paper's rules written literally, on lists of 0 to 6
# elements (and a few values that are not lists) with every index and bound
# from -9 to 9, a few integers past 32 bits, and omitted bounds. Compile and
# run (bend FormalIndexTest.bend -o t && ./t). The answer is two tallies,
# indexing then slices, each:
#   seen         the cases
#   defined      of which the semantics defines a value
#   wrong        of which E.apply_index / E.finish_slice_bound answers another
#   wrong_eval   of which E.eval of the expression answers another
#   wrong_paper  of which the paper's rule, computed literally on small
#                integers (paper_index, paper_slice below), gives another
# The last three must be 0.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Word64.bend as W
import ./FormalIndex.bend as S

type Tally is Data:
  tally{seen: U32, defined: U32, wrong: U32, wrong_eval: U32, wrong_paper: U32}

# an integer of the test: its word, and for a small one (small = True) the
# integer plus 100 as a U32, on which the paper's rules are computed
type IntCase is Data:
  int_case{value: W.W64, small: Bool, off: U32}

def pos(+k: U32) -> IntCase:
  int_case{W.W64{0, k}, True{}, U32.add(100, k)}

def neg(+k: U32) -> IntCase:
  int_case{W.i64_neg(W.W64{0, k}), True{}, U32.sub(100, k)}

def big(hi: U32, lo: U32) -> IntCase:
  int_case{W.W64{hi, lo}, False{}, 0}

def ints() -> List<&2, IntCase>:
  [
    pos(0), pos(1), pos(2), pos(3), pos(4), pos(5), pos(6), pos(7), pos(8), pos(9),
    neg(1), neg(2), neg(3), neg(4), neg(5), neg(6), neg(7), neg(8), neg(9),
    big(0, 4294967295), big(1, 0), big(1, 2), big(2147483647, 4294967295),
    big(2147483648, 0), big(4294967295, 0), big(4294967295, 1), big(4294967294, 5),
  ]

def elems() -> List<&2, A.CypherValue>:
  [A.int(10), A.cypher_string{"b"}, A.cypher_null{}, A.int(13), A.cypher_bool{True{}}, A.cypher_list{[A.int(1)]}]

def take_n(xs: List<&2, A.CypherValue>, n: Nat) -> List<&2, A.CypherValue>:
  match xs:
    case Nil{}:
      Nil{}
    case x <> rest:
      match n:
        case 0n:
          Nil{}
        case 1n+p:
          x <> take_n(rest, p)

def bases() -> List<&2, A.CypherValue>:
  [
    A.cypher_list{Nil{}},
    A.cypher_list{take_n(elems(), 1n)},
    A.cypher_list{take_n(elems(), 2n)},
    A.cypher_list{take_n(elems(), 3n)},
    A.cypher_list{take_n(elems(), 4n)},
    A.cypher_list{take_n(elems(), 5n)},
    A.cypher_list{take_n(elems(), 6n)},
    A.cypher_null{},
    A.cypher_string{"abcd"},
    A.int(3),
    A.cypher_map{Nil{}},
    A.cypher_bytes{[1, 2, 3]},
  ]

# indexes that are not integers
def others() -> List<&2, A.CypherValue>:
  [A.cypher_null{}, A.cypher_string{"a"}, A.cypher_bool{True{}}, A.cypher_list{Nil{}}]

# --- the paper's rules, literally, on integers kept as i + 100 ------------------

# w_p, counting positions up from cur
def at(ws: List<&2, A.CypherValue>, +cur: U32, +p: U32) -> A.CypherValue:
  match ws:
    case Nil{}:
      A.cypher_null{}
    case w <> rest:
      Bool.pick(A.CypherValue, U32.is_eq(cur, p), w, at(rest, U32.add(cur, 1), p))

def count(ws: List<&2, A.CypherValue>) -> U32:
  match ws:
    case Nil{}:
      0
    case w <> rest:
      U32.add(count(rest), 1)

# w_i if 0 <= i < m; w_(m+i) if -m <= i < 0; null if i < -m or i >= m
def paper_index_m(+ws: List<&2, A.CypherValue>, +i: U32, +m: U32) -> A.CypherValue:
  Bool.pick(
    A.CypherValue,
    Bool.and(U32.is_ge(i, 100), U32.is_lt(i, U32.add(100, m))),
    at(ws, 100, i),
    Bool.pick(
      A.CypherValue,
      Bool.and(U32.is_ge(i, U32.sub(100, m)), U32.is_lt(i, 100)),
      at(ws, 100, U32.add(m, i)),
      A.cypher_null{}
    )
  )

def paper_index(+ws: List<&2, A.CypherValue>, i: U32) -> A.CypherValue:
  paper_index_m(ws, i, count(ws))

# the elements at the positions lo .. hi (both included), positions from cur
def keep(ws: List<&2, A.CypherValue>, +cur: U32, +lo: U32, +hi: U32) -> List<&2, A.CypherValue>:
  match ws:
    case Nil{}:
      Nil{}
    case w <> rest:
      List.append(
        &2,
        A.CypherValue,
        Bool.pick(List<&2, A.CypherValue>, Bool.and(U32.is_le(lo, cur), U32.is_le(cur, hi)), [w], Nil{}),
        keep(rest, U32.add(cur, 1), lo, hi)
      )

# i' = i if i >= 0, m + i otherwise
def primed(+i: U32, m: U32) -> U32:
  Bool.pick(U32, U32.is_ge(i, 100), i, U32.add(i, m))

# list(w_max(0,i') .. w_min(m-1,j'-1)) if i' <= j', i' < m, j' > 0; list()
# otherwise
def paper_slice_p(+ws: List<&2, A.CypherValue>, +i: U32, +j: U32, +m: U32) -> List<&2, A.CypherValue>:
  Bool.pick(
    List<&2, A.CypherValue>,
    Bool.and(U32.is_le(i, j), Bool.and(U32.is_lt(i, U32.add(100, m)), U32.is_gt(j, 100))),
    keep(ws, 100, U32.max(100, i), U32.min(U32.sub(U32.add(100, m), 1), U32.sub(j, 1))),
    Nil{}
  )

# start and stop: i + 100, or 0 for an omitted bound (e[e1..] = e[e1..m],
# e[..e2] = e[0..e2])
def paper_slice_m(+ws: List<&2, A.CypherValue>, +i: U32, +j: U32, +m: U32) -> List<&2, A.CypherValue>:
  paper_slice_p(
    ws,
    primed(Bool.pick(U32, U32.is_eq(i, 0), 100, i), m),
    primed(Bool.pick(U32, U32.is_eq(j, 0), U32.add(100, m), j), m),
    m
  )

def paper_slice(+ws: List<&2, A.CypherValue>, i: U32, j: U32) -> List<&2, A.CypherValue>:
  match ws:
    case Nil{}:
      Nil{}
    case +w <> +rest:
      paper_slice_m(w <> rest, i, j, count(w <> rest))

# --- the tally ---------------------------------------------------------------------

def agrees(spec: Maybe<&2, A.CypherValue>, got: R.CypherEval<A.CypherValue>) -> Bool:
  match spec:
    case None{}:
      True{}
    case Some{v}:
      match got:
        case R.eval_ok{w}:
          R.value_eq(v, w)
        case R.eval_error{error}:
          False{}

def same(spec: Maybe<&2, A.CypherValue>, ref: Maybe<&2, A.CypherValue>) -> Bool:
  match spec:
    case None{}:
      True{}
    case Some{v}:
      match ref:
        case None{}:
          True{}
        case Some{w}:
          R.value_eq(v, w)

def defined(spec: Maybe<&2, A.CypherValue>) -> U32:
  match spec:
    case None{}:
      0
    case Some{v}:
      1

def bad(ok: Bool) -> U32:
  match ok:
    case True{}:
      0
    case False{}:
      1

def note(
  t: Tally,
  +spec: Maybe<&2, A.CypherValue>,
  got: R.CypherEval<A.CypherValue>,
  got_eval: R.CypherEval<A.CypherValue>,
  ref: Maybe<&2, A.CypherValue>
) -> Tally:
  match t:
    case tally{seen, known, wrong, wrong_eval, wrong_paper}:
      tally{
        U32.add(seen, 1),
        U32.add(known, defined(spec)),
        U32.add(wrong, bad(agrees(spec, got))),
        U32.add(wrong_eval, bad(agrees(spec, got_eval))),
        U32.add(wrong_paper, bad(same(spec, ref)))
      }

# --- indexing ------------------------------------------------------------------------

def index_ref(base: A.CypherValue, c: IntCase) -> Maybe<&2, A.CypherValue>:
  match base:
    case A.cypher_list{ws}:
      match c:
        case int_case{value, small, off}:
          match small:
            case True{}:
              Some{paper_index(ws, off)}
            case False{}:
              None{}
    case _:
      None{}

def case_value(c: IntCase) -> W.W64:
  match c:
    case int_case{value, small, off}:
      value

def index_one(+base: A.CypherValue, +i: A.CypherValue, ref: Maybe<&2, A.CypherValue>, t: Tally) -> Tally:
  note(
    t,
    S.v_index(base, i),
    E.apply_index(i, base),
    E.eval_default(A.expr_index{A.expr_literal{base}, A.expr_literal{i}}, R.empty_database(), Nil{}, Nil{}),
    ref
  )

def index_ints(cs: List<&2, IntCase>, +base: A.CypherValue, t: Tally) -> Tally:
  match cs:
    case Nil{}:
      t
    case +c <> rest:
      index_ints(rest, base, index_one(base, A.cypher_integer{case_value(c)}, index_ref(base, c), t))

def index_others(vs: List<&2, A.CypherValue>, +base: A.CypherValue, t: Tally) -> Tally:
  match vs:
    case Nil{}:
      t
    case v <> rest:
      index_others(rest, base, index_one(base, v, None{}, t))

def index_bases(bs: List<&2, A.CypherValue>, t: Tally) -> Tally:
  match bs:
    case Nil{}:
      t
    case +b <> rest:
      index_bases(rest, index_others(others(), b, index_ints(ints(), b, t)))

# --- slices --------------------------------------------------------------------------

def some_all(cs: List<&2, IntCase>) -> List<&2, Maybe<&2, IntCase>>:
  match cs:
    case Nil{}:
      Nil{}
    case c <> rest:
      Some{c} <> some_all(rest)

def bounds() -> List<&2, Maybe<&2, IntCase>>:
  None{} <> some_all(ints())

def word(b: Maybe<&2, IntCase>) -> Maybe<&2, W.W64>:
  match b:
    case None{}:
      None{}
    case Some{c}:
      Some{case_value(c)}

def bnd(b: Maybe<&2, IntCase>) -> E.CypherSliceBound:
  match b:
    case None{}:
      E.slice_bound_omitted{}
    case Some{c}:
      E.slice_bound_of(case_value(c))

def lit(b: Maybe<&2, IntCase>) -> Maybe<&2, A.CypherExpr>:
  match b:
    case None{}:
      None{}
    case Some{c}:
      Some{A.expr_literal{A.cypher_integer{case_value(c)}}}

# i + 100 of a small bound, 0 of an omitted one, 1 of a big one
def bound_off(b: Maybe<&2, IntCase>) -> U32:
  match b:
    case None{}:
      0
    case Some{int_case{value, small, off}}:
      match small:
        case True{}:
          off
        case False{}:
          1

def slice_ref_go(usable: Bool, ws: List<&2, A.CypherValue>, i: U32, j: U32) -> Maybe<&2, A.CypherValue>:
  match usable:
    case True{}:
      Some{A.cypher_list{paper_slice(ws, i, j)}}
    case False{}:
      None{}

def slice_ref(base: A.CypherValue, +i: U32, +j: U32) -> Maybe<&2, A.CypherValue>:
  match base:
    case A.cypher_list{ws}:
      slice_ref_go(Bool.and(U32.is_ne(i, 1), U32.is_ne(j, 1)), ws, i, j)
    case _:
      None{}

def slice_one(+base: A.CypherValue, +s: Maybe<&2, IntCase>, +e: Maybe<&2, IntCase>, t: Tally) -> Tally:
  note(
    t,
    S.v_slice(base, word(s), word(e)),
    E.finish_slice_bound(base, bnd(s), bnd(e), E.slice_bound_omitted{}),
    E.eval_default(A.expr_slice{A.expr_literal{base}, lit(s), lit(e), None{}}, R.empty_database(), Nil{}, Nil{}),
    slice_ref(base, bound_off(s), bound_off(e))
  )

def slice_stops(es: List<&2, Maybe<&2, IntCase>>, +base: A.CypherValue, +s: Maybe<&2, IntCase>, t: Tally) -> Tally:
  match es:
    case Nil{}:
      t
    case e <> rest:
      slice_stops(rest, base, s, slice_one(base, s, e, t))

def slice_starts(ss: List<&2, Maybe<&2, IntCase>>, +base: A.CypherValue, t: Tally) -> Tally:
  match ss:
    case Nil{}:
      t
    case s <> rest:
      slice_starts(rest, base, slice_stops(bounds(), base, s, t))

def slice_bases(bs: List<&2, A.CypherValue>, t: Tally) -> Tally:
  match bs:
    case Nil{}:
      t
    case b <> rest:
      slice_bases(rest, slice_starts(bounds(), b, t))

def main() -> Tally & Tally:
  (index_bases(bases(), tally{0, 0, 0, 0, 0}), slice_bases(bases(), tally{0, 0, 0, 0, 0}))
