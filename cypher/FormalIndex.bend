# The semantics of list indexing e[e'] and of list slices e[e1..e2], e[e1..],
# e[..e2], written from "Formal Semantics of the Language Cypher" (Francis et
# al., arXiv:1802.09984v2), section 6.1, "Operations on non-empty lists" and
# "Operations on empty lists" (page 15). FormalIndexProof.bend proves that the
# evaluator returns every value this file defines.
#
# The paper speaks of a list w_0 .. w_(m-1), of an integer i and of the
# element w_i. Here a list is walked element by element, and a position is a
# U32 counted down (or up) one element a step:
#   - nth(ws, i) is w_i, exactly, for a list of any length (see nth);
#   - m is len(ws), counted in a U32: it is the number of elements only for a
#     list SHORTER THAN 2^32 elements. Every rule that mentions m (a negative
#     index, a slice) is the paper's rule for such lists only;
#   - an integer is a 64-bit two's complement word (Word64.bend). One whose
#     magnitude is 2^32 or more is outside a list shorter than 2^32, on either
#     side, and is treated so (null for an index, the list's end for a bound).
# The paper has no rule for the rest; here they are the TCK's: null where the
# list, the index or a bound is null (Map2 [3], [4], List3 [9]), and a TypeError
# for another value (List1 [6] to [9], Map2 [8]). Undefined: a slice with a step,
# which no source has.
import Base
import ./Ast.bend as A
import ./Word64.bend as W
import ./Outcome.bend as O

# m: the number of elements of w_0 .. w_(m-1) (modulo 2^32: see above)
def len(ws: List<&2, A.CypherValue>) -> U32:
  match ws:
    case Nil{}:
      0
    case w <> rest:
      U32.add(1, len(rest))

# w_i for 0 <= i < m, null for i >= m: w_0 is the first element, and w_i for
# i > 0 is element i - 1 of the rest. The walk ends at i = 0 or at the list's
# end, so i - 1 never wraps: this is the paper's w_i for a list of any length.
def nth(ws: List<&2, A.CypherValue>, +i: U32) -> A.CypherValue:
  match ws:
    case Nil{}:
      A.cypher_null{}
    case w <> rest:
      Bool.pick(A.CypherValue, U32.is_eq(i, 0), w, nth(rest, U32.sub(i, 1)))

# a negative index i = -k: w_(m+i) = w_(m-k) if -m <= i (k <= m), null if
# i < -m (k > m)
def nth_from_end(+ws: List<&2, A.CypherValue>, +k: U32) -> A.CypherValue:
  Bool.pick(A.CypherValue, U32.is_gt(k, len(ws)), A.cypher_null{}, nth(ws, U32.sub(len(ws), k)))

# list(w_0 .. w_(m-1))[i], the integer i given as its sign and its magnitude
# |i|:
#   on the empty list              null
#   w_i       if 0 <= i < m        (nth; null if i >= m)
#   w_(m+i)   if -m <= i < 0       (nth_from_end; null if i < -m)
#   null      if i < -m or i >= m  (also: |i| >= 2^32, with m < 2^32)
def index_signed(ws: List<&2, A.CypherValue>, negative: Bool, magnitude: W.W64) -> A.CypherValue:
  match ws:
    case Nil{}:
      A.cypher_null{}
    case +w <> +rest:
      match magnitude:
        case W.W64{high, +low}:
          Bool.pick(
            A.CypherValue,
            U32.is_zero(high),
            Bool.pick(A.CypherValue, negative, nth_from_end(w <> rest, low), nth(w <> rest, low)),
            A.cypher_null{}
          )

# [[e[e']]] where [[e]] is the list ws and [[e']] = i
def v_index(ws: List<&2, A.CypherValue>, i: A.CypherValue) -> O.Outcome:
  match i:
    case A.cypher_null{}:
      O.gives{A.cypher_null{}}
    case A.cypher_integer{+n}:
      O.gives{index_signed(ws, W.i64_is_neg(n), W.i64_abs(n))}
    case _:
      O.type_error()

# --- Slices ---------------------------------------------------------------------
#
# The paper: [[e[e1..e2]]] = list(w_max(0,i') .. w_min(m-1,j'-1)) if i' <= j',
# i' < m and j' > 0, and list() otherwise, where i' = i if i >= 0 and m + i
# otherwise, and j' likewise from j.
#
# It is written here with both ends brought into 0..m first:
#   a = min(m, max(0, i'))     b = min(m, max(0, j'))
#   the slice is the b - a elements that follow the first a, if a <= b, and
#   list() otherwise.
# This is the same list: if i' >= m then a = m, nothing follows the first m
# elements; if j' <= 0 then b = 0 <= a and b - a = 0 elements (or a > b); if
# i' > j' then a >= b, no elements; otherwise a = max(0, i'), b = min(m, j')
# and the b - a elements after the first a are w_a .. w_(b-1), which is
# w_max(0,i') .. w_min(m-1,j'-1). (FormalIndexTest.bend compares the two
# forms on small lists.)

# min(m, i): an end counted from the start, i >= 0
def from_start(+i: U32, +m: U32) -> U32:
  Bool.pick(U32, U32.is_gt(i, m), m, i)

# max(0, m - k): an end counted from the end, the integer -k
def from_end(+k: U32, +m: U32) -> U32:
  Bool.pick(U32, U32.is_ge(k, m), 0, U32.sub(m, k))

# an end of the slice, in 0..m: of an integer bound, or the default where the
# bound is omitted (e[e1..] = e[e1..m], e[..e2] = e[0..e2]). A magnitude of
# 2^32 or more counts as 2^32 - 1, which is m or more.
def position(bound: Maybe<&2, W.W64>, +m: U32, default: U32) -> U32:
  match bound:
    case None{}:
      default
    case Some{+n}:
      Bool.pick(U32, W.i64_is_neg(n), from_end(W.u32_saturated(W.i64_abs(n)), m), from_start(W.u32_saturated(n), m))

# what follows the first i elements: w_i .. w_(m-1)
def drop(ws: List<&2, A.CypherValue>, +i: U32) -> List<&2, A.CypherValue>:
  match ws:
    case Nil{}:
      Nil{}
    case +w <> +rest:
      Bool.pick(List<&2, A.CypherValue>, U32.is_eq(i, 0), w <> rest, drop(rest, U32.sub(i, 1)))

# the elements at offsets p, p + 1, .. below n: with p = 0, the first n
def upto(ws: List<&2, A.CypherValue>, +p: U32, +n: U32) -> List<&2, A.CypherValue>:
  match ws:
    case Nil{}:
      Nil{}
    case w <> rest:
      Bool.pick(List<&2, A.CypherValue>, U32.is_ge(p, n), Nil{}, w <> upto(rest, U32.add(p, 1), n))

# w_a .. w_(b-1): the b - a elements after the first a, none if a > b
def between(ws: List<&2, A.CypherValue>, +a: U32, +b: U32) -> List<&2, A.CypherValue>:
  Bool.pick(List<&2, A.CypherValue>, U32.is_ge(b, a), upto(drop(ws, a), 0, U32.sub(b, a)), Nil{})

# w_i' .. w_(j'-1) where the bounds are the integers start and stop, None{} for
# a bound that is omitted: e[e1..] and e[..e2]. On the empty list, list()
def slice(+ws: List<&2, A.CypherValue>, start: Maybe<&2, W.W64>, stop: Maybe<&2, W.W64>) -> List<&2, A.CypherValue>:
  +m = len(ws)
  between(ws, position(start, m, 0), position(stop, m, m))

# a bound of a slice: an integer, omitted (None{}), or null
type Bound is Data:
  at{n: Maybe<&2, W.W64>}
  nowhere{}

# [[e[e1..e2]]] where [[e]] = base
def v_slice(base: A.CypherValue, start: Bound, stop: Bound) -> O.Outcome:
  match base start stop:
    case A.cypher_null{} _ _:
      O.gives{A.cypher_null{}}
    case A.cypher_list{ws} at{i} at{j}:
      O.gives{A.cypher_list{slice(ws, i, j)}}
    case A.cypher_list{_} _ _:
      O.gives{A.cypher_null{}}
    case _ _ _:
      O.type_error()
