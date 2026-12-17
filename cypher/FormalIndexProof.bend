# The proof that the evaluator's list indexing and list slices return every
# value FormalIndex.bend defines (the paper's rules, page 15):
#   index_value   E.apply_index(i, base) against S.v_index
#   slice_value   E.finish_slice_bound(base, bound(start), bound(stop),
#                 E.slice_bound_omitted{}) against S.v_slice: the function the
#                 evaluator calls once a slice's base and bounds are values,
#                 here with no step (the paper has none)
# Both hold for every value, with no hypothesis. What they say of the paper
# is in FormalIndex.bend (lists shorter than 2^32 elements).
#
# FormalLaws.bend's law `sound` is open in any file that imports it without
# proving it (FormalProof.bend proves it), so `bend FormalIndexProof.bend`
# ends with "1 TODO found": that law, nothing of this file.
# Written by tools/formal_index_gen.py (the text is tools/formal_index_proof.tpl;
# the generator fills in the case analyses). Edit those, not this file.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Word64.bend as W
import ./FormalLaws.bend as L
import ./FormalIndex.bend as S

# --- a U32 against 0 -------------------------------------------------------------
#
# `match index: case 0` (R.runtime_list_get, R.runtime_list_drop) reads the
# index bit by bit, and U32.is_eq(index, 0) (the semantics) compares the two
# words from the top bit down. Both say "every bit is 0": u32_wz.

def zeros(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      WCon{False{}, zeros(p)}

# every bit of the word is 0
def wz(n: Nat, w: Word(n)) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+p:
      match w:
        case WCon{b, t}:
          match b:
            case True{}:
              False{}
            case False{}:
              wz(p, t)

def u32_wz(i: U32) -> Bool:
  match i:
    case U32{x}:
      wz(32n, x)

def fin_t(c: Cmp) -> {False{} == Cmp.is_eq(Word.cmp.fin(True{}, False{}, c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def fin_f(c: Cmp, -z: Bool, ih: {z == Cmp.is_eq(c) : Bool}) -> {z == Cmp.is_eq(Word.cmp.fin(False{}, False{}, c)) : Bool}:
  match c:
    case LT{}:
      ih
    case EQ{}:
      ih
    case GT{}:
      ih

def wz_is_zero(n: Nat, w: Word(n)) -> {wz(n, w) == Cmp.is_eq(Word.cmp(n, w, zeros(n))) : Bool}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{b, +t}:
          match b:
            case True{}:
              fin_t(Word.cmp(p, t, zeros(p)))
            case False{}:
              fin_f(Word.cmp(p, t, zeros(p)), wz(p, t), wz_is_zero(p, t))

def u32_wz_is_zero(i: U32) -> {u32_wz(i) == U32.is_eq(i, 0) : Bool}:
  match i:
    case U32{x}:
      wz_is_zero(32n, x)

# R.runtime_list_get on a non-empty list: the head at index 0, and the rest
# at index - 1 otherwise
def get_unfold(+w: A.CypherValue, +rest: List<&2, A.CypherValue>, i: U32) -> {Bool.pick(Maybe<&2, A.CypherValue>, u32_wz(i), Some{w}, R.runtime_list_get(A.CypherValue, rest, U32.sub(i, 1))) == R.runtime_list_get(A.CypherValue, w <> rest, i) : Maybe<&2, A.CypherValue>}:
  match i:
    case U32{WCon{True{}, t}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, t}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, t}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def get_step(+w: A.CypherValue, +rest: List<&2, A.CypherValue>, +i: U32) -> {Bool.pick(Maybe<&2, A.CypherValue>, U32.is_eq(i, 0), Some{w}, R.runtime_list_get(A.CypherValue, rest, U32.sub(i, 1))) == R.runtime_list_get(A.CypherValue, w <> rest, i) : Maybe<&2, A.CypherValue>}:
  %u32_wz_is_zero(i) : {Bool.pick(Maybe<&2, A.CypherValue>, _, Some{w}, R.runtime_list_get(A.CypherValue, rest, U32.sub(i, 1))) == R.runtime_list_get(A.CypherValue, w <> rest, i) : Maybe<&2, A.CypherValue>}
  get_unfold(w, rest, i)

# --- e[e'] -------------------------------------------------------------------------

# the evaluator's answer for what R.index_get found
def found(g: Maybe<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  E.maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, g, R.eval_ok{A.cypher_null{}}, value => R.eval_ok{value})

def nth_pick(c: Bool, +w: A.CypherValue, -g: Maybe<&2, A.CypherValue>, -v: A.CypherValue, ih: {found(g) == R.eval_ok{v} : R.CypherEval<A.CypherValue>}) -> {found(Bool.pick(Maybe<&2, A.CypherValue>, c, Some{w}, g)) == R.eval_ok{Bool.pick(A.CypherValue, c, w, v)} : R.CypherEval<A.CypherValue>}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih

# a non-negative index: the evaluator's walk finds w_i, or the list's end
def get_nth(ws: List<&2, A.CypherValue>, +i: U32) -> {E.index_result(A.cypher_list{ws}, i) == R.eval_ok{S.nth(ws, i)} : R.CypherEval<A.CypherValue>}:
  match ws:
    case Nil{}:
      {==}
    case +w <> +rest:
      %get_step(w, rest, i) : {found(_) == R.eval_ok{S.nth(w <> rest, i)} : R.CypherEval<A.CypherValue>}
      nth_pick(U32.is_eq(i, 0), w, R.runtime_list_get(A.CypherValue, rest, U32.sub(i, 1)), S.nth(rest, U32.sub(i, 1)), get_nth(rest, U32.sub(i, 1)))

# m: the evaluator's length is the semantics'
def len_eq(ws: List<&2, A.CypherValue>) -> {R.runtime_list_length(A.CypherValue, ws) == S.len(ws) : U32}:
  match ws:
    case Nil{}:
      {==}
    case w <> rest:
      Equal.cong(U32, U32, x => U32.add(1, x), R.runtime_list_length(A.CypherValue, rest), S.len(rest), len_eq(rest))

def neg_pick(c: Bool, -x: R.CypherEval<A.CypherValue>, -v: A.CypherValue, h: {x == R.eval_ok{v} : R.CypherEval<A.CypherValue>}) -> {Bool.pick(R.CypherEval<A.CypherValue>, c, R.eval_ok{A.cypher_null{}}, x) == R.eval_ok{Bool.pick(A.CypherValue, c, A.cypher_null{}, v)} : R.CypherEval<A.CypherValue>}:
  match c:
    case True{}:
      {==}
    case False{}:
      h

# a negative index -k
def get_from_end(+ws: List<&2, A.CypherValue>, +k: U32) -> {E.apply_negative_index(A.cypher_list{ws}, k) == R.eval_ok{S.nth_from_end(ws, k)} : R.CypherEval<A.CypherValue>}:
  %len_eq(ws) : {E.apply_negative_index(A.cypher_list{ws}, k) == R.eval_ok{Bool.pick(A.CypherValue, U32.is_gt(k, _), A.cypher_null{}, S.nth(ws, U32.sub(_, k)))} : R.CypherEval<A.CypherValue>}
  neg_pick(U32.is_gt(k, R.runtime_list_length(A.CypherValue, ws)), E.index_result(A.cypher_list{ws}, U32.sub(R.runtime_list_length(A.CypherValue, ws), k)), S.nth(ws, U32.sub(R.runtime_list_length(A.CypherValue, ws), k)), get_nth(ws, U32.sub(R.runtime_list_length(A.CypherValue, ws), k)))

def mag_pick(c: Bool, -x: R.CypherEval<A.CypherValue>, -v: A.CypherValue, h: {x == R.eval_ok{v} : R.CypherEval<A.CypherValue>}) -> {Bool.pick(R.CypherEval<A.CypherValue>, c, x, R.eval_ok{A.cypher_null{}}) == R.eval_ok{Bool.pick(A.CypherValue, c, v, A.cypher_null{})} : R.CypherEval<A.CypherValue>}:
  match c:
    case True{}:
      h
    case False{}:
      {==}

# on the empty list every branch of the evaluator answers null
def nil_neg(z: Bool, g: Bool) -> {Bool.pick(R.CypherEval<A.CypherValue>, z, Bool.pick(R.CypherEval<A.CypherValue>, g, R.eval_ok{A.cypher_null{}}, R.eval_ok{A.cypher_null{}}), R.eval_ok{A.cypher_null{}}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}:
  match z g:
    case True{} True{}:
      {==}
    case True{} False{}:
      {==}
    case False{} g:
      {==}

def nil_pos(z: Bool) -> {Bool.pick(R.CypherEval<A.CypherValue>, z, R.eval_ok{A.cypher_null{}}, R.eval_ok{A.cypher_null{}}) == R.eval_ok{A.cypher_null{}} : R.CypherEval<A.CypherValue>}:
  match z:
    case True{}:
      {==}
    case False{}:
      {==}

# an integer index, by its sign and magnitude
def index_signed(ws: List<&2, A.CypherValue>, negative: Bool, magnitude: W.W64) -> {E.apply_index_magnitude(A.cypher_list{ws}, negative, magnitude) == R.eval_ok{S.index_signed(ws, negative, magnitude)} : R.CypherEval<A.CypherValue>}:
  match ws:
    case Nil{}:
      match negative:
        case True{}:
          match magnitude:
            case W.W64{high, low}:
              nil_neg(U32.is_zero(high), U32.is_gt(low, 0))
        case False{}:
          match magnitude:
            case W.W64{high, low}:
              nil_pos(U32.is_zero(high))
    case +w <> +rest:
      match negative:
        case True{}:
          match magnitude:
            case W.W64{high, +low}:
              mag_pick(U32.is_zero(high), E.apply_negative_index(A.cypher_list{w <> rest}, low), S.nth_from_end(w <> rest, low), get_from_end(w <> rest, low))
        case False{}:
          match magnitude:
            case W.W64{high, +low}:
              mag_pick(U32.is_zero(high), E.index_result(A.cypher_list{w <> rest}, low), S.nth(w <> rest, low), get_nth(w <> rest, low))

# [[e[e']]]: the evaluator returns the value the semantics defines
def index_value(+base: A.CypherValue, +i: A.CypherValue) -> {E.apply_index(i, base) == L.defined_as(S.v_index(base, i), E.apply_index(i, base)) : R.CypherEval<A.CypherValue>}:
  match base:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+ws}:
      match i:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+n}:
          index_signed(ws, W.i64_is_neg(n), W.i64_abs(n))
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{+y0}:
          {==}
        case A.cypher_relationship{+y0}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{+x0}:
      {==}
    case A.cypher_relationship{+x0}:
      {==}
    case A.cypher_path{+x0}:
      {==}


# --- slices: the walks ---------------------------------------------------------------

# the remainder of a division's (quotient, remainder)
def rem(-m: Nat, qr: Word(m) & U32) -> U32:
  (q, r) = qr
  r

# dividing by 1 leaves no remainder, bit after bit: one step of the long
# division from the remainder 0
def div1_step(-p: Nat, a0: Bool, qr: Word(p) & U32, h: {0 == rem(p, qr) : U32}) -> {0 == rem(1n+p, U32.divmod.go.rec(p, a0, 1, qr)) : U32}:
  match a0:
    case True{}:
      match qr:
        case (q, r):
          %h : {0 == rem(1n+p, U32.divmod.go.rec(p, True{}, 1, (q, _))) : U32}
          {==}
    case False{}:
      match qr:
        case (q, r):
          %h : {0 == rem(1n+p, U32.divmod.go.rec(p, False{}, 1, (q, _))) : U32}
          {==}

def div1(m: Nat, a: Word(m)) -> {0 == rem(m, U32.divmod.go(m, a, 1)) : U32}:
  match m:
    case 0n:
      match a:
        case WNil{}:
          {==}
    case 1n+(+p):
      match a:
        case WCon{a0, +hi}:
          div1_step(p, a0, U32.divmod.go(p, hi, 1), div1(p, hi))

def fin_rem(qr: Word(32n) & U32) -> {rem(32n, qr) == U32.mod.fin(qr) : U32}:
  match qr:
    case (q, r):
      {==}

# every index is a multiple of the step 1 (the evaluator keeps the elements
# whose index is a multiple of the step)
def mod1(i: U32) -> {True{} == U32.is_eq(U32.mod(i, 1), 0) : Bool}:
  match i:
    case U32{+x}:
      Equal.cong(U32, Bool, r => U32.is_eq(r, 0), 0, U32.mod.fin(U32.divmod.go(32n, x, 1)), Equal.trans(U32, 0, rem(32n, U32.divmod.go(32n, x, 1)), U32.mod.fin(U32.divmod.go(32n, x, 1)), div1(32n, x), fin_rem(U32.divmod.go(32n, x, 1))))

# R.runtime_list_drop on a non-empty list
def drop_unfold(+w: A.CypherValue, +rest: List<&2, A.CypherValue>, i: U32) -> {Bool.pick(List<&2, A.CypherValue>, u32_wz(i), w <> rest, R.runtime_list_drop(A.CypherValue, rest, U32.sub(i, 1))) == R.runtime_list_drop(A.CypherValue, w <> rest, i) : List<&2, A.CypherValue>}:
  match i:
    case U32{WCon{True{}, t}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, t}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, t}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

def drop_step(+w: A.CypherValue, +rest: List<&2, A.CypherValue>, +i: U32) -> {Bool.pick(List<&2, A.CypherValue>, U32.is_eq(i, 0), w <> rest, R.runtime_list_drop(A.CypherValue, rest, U32.sub(i, 1))) == R.runtime_list_drop(A.CypherValue, w <> rest, i) : List<&2, A.CypherValue>}:
  %u32_wz_is_zero(i) : {Bool.pick(List<&2, A.CypherValue>, _, w <> rest, R.runtime_list_drop(A.CypherValue, rest, U32.sub(i, 1))) == R.runtime_list_drop(A.CypherValue, w <> rest, i) : List<&2, A.CypherValue>}
  drop_unfold(w, rest, i)

# R.runtime_list_drop on the empty list (it reads the count's bits first)
def drop_nil(i: U32) -> {R.runtime_list_drop(A.CypherValue, Nil{}, i) == Nil{} : List<&2, A.CypherValue>}:
  match i:
    case U32{WCon{True{}, t}}:
      {==}
    case U32{WCon{False{}, WCon{True{}, t}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{True{}, t}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, t}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{True{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}
    case U32{WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WCon{False{}, WNil{}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}}:
      {==}

# what follows the first i elements
def drop_eq(ws: List<&2, A.CypherValue>, +i: U32) -> {R.runtime_list_drop(A.CypherValue, ws, i) == S.drop(ws, i) : List<&2, A.CypherValue>}:
  match ws:
    case Nil{}:
      drop_nil(i)
    case +w <> +rest:
      %drop_step(w, rest, i) : {_ == S.drop(w <> rest, i) : List<&2, A.CypherValue>}
      Equal.cong(List<&2, A.CypherValue>, List<&2, A.CypherValue>, x => Bool.pick(List<&2, A.CypherValue>, U32.is_eq(i, 0), w <> rest, x), R.runtime_list_drop(A.CypherValue, rest, U32.sub(i, 1)), S.drop(rest, U32.sub(i, 1)), drop_eq(rest, U32.sub(i, 1)))

def walk_pick(c: Bool, -x: List<&2, A.CypherValue>, -acc: List<&2, A.CypherValue>, -h: A.CypherValue, -u: List<&2, A.CypherValue>, ih: {x == List.reverse.go(&2, A.CypherValue, h <> acc, u) : List<&2, A.CypherValue>}) -> {Bool.pick(List<&2, A.CypherValue>, c, List.reverse(&2, A.CypherValue, acc), x) == List.reverse.go(&2, A.CypherValue, acc, Bool.pick(List<&2, A.CypherValue>, c, Nil{}, h <> u)) : List<&2, A.CypherValue>}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih

# the evaluator's walk with step 1: it keeps, in an accumulator it reverses
# at the end, the elements at the indexes below the stop
def walk_upto(items: List<&2, A.CypherValue>, +index: U32, +end: U32, +acc: List<&2, A.CypherValue>) -> {R.slice_items_go(A.CypherValue, items, index, Some{end}, 1, acc) == List.reverse.go(&2, A.CypherValue, acc, S.upto(items, index, end)) : List<&2, A.CypherValue>}:
  match items:
    case Nil{}:
      {==}
    case +h <> +t:
      %mod1(index) : {Bool.pick(List<&2, A.CypherValue>, U32.is_ge(index, end), List.reverse(&2, A.CypherValue, acc), R.slice_items_go(A.CypherValue, t, U32.add(index, 1), Some{end}, 1, Bool.pick(List<&2, A.CypherValue>, _, h <> acc, acc))) == List.reverse.go(&2, A.CypherValue, acc, S.upto(h <> t, index, end)) : List<&2, A.CypherValue>}
      walk_pick(U32.is_ge(index, end), R.slice_items_go(A.CypherValue, t, U32.add(index, 1), Some{end}, 1, h <> acc), acc, h, S.upto(t, U32.add(index, 1), end), walk_upto(t, U32.add(index, 1), end, h <> acc))

# the walk from index 0 with the stop the evaluator computes: b - a, or 0
# where b < a
def walk_between(c: Bool, xs: List<&2, A.CypherValue>, +n: U32) -> {R.slice_items_go(A.CypherValue, xs, 0, Bool.pick(Maybe<&2, U32>, c, Some{n}, Some{0}), 1, Nil{}) == Bool.pick(List<&2, A.CypherValue>, c, S.upto(xs, 0, n), Nil{}) : List<&2, A.CypherValue>}:
  match c:
    case True{}:
      walk_upto(xs, 0, n, Nil{})
    case False{}:
      match xs:
        case Nil{}:
          {==}
        case h <> t:
          {==}

# a slice between two positions
def slice_between(+ws: List<&2, A.CypherValue>, +a: U32, +b: U32) -> {E.apply_slice(A.cypher_list{ws}, Some{a}, Some{b}, 1) == R.eval_ok{A.cypher_list{S.between(ws, a, b)}} : R.CypherEval<A.CypherValue>}:
  %drop_eq(ws, a) : {E.apply_slice(A.cypher_list{ws}, Some{a}, Some{b}, 1) == R.eval_ok{A.cypher_list{Bool.pick(List<&2, A.CypherValue>, U32.is_ge(b, a), S.upto(_, 0, U32.sub(b, a)), Nil{})}} : R.CypherEval<A.CypherValue>}
  Equal.cong(List<&2, A.CypherValue>, R.CypherEval<A.CypherValue>, x => R.eval_ok{A.cypher_list{x}}, R.slice_items_go(A.CypherValue, R.runtime_list_drop(A.CypherValue, ws, a), 0, Bool.pick(Maybe<&2, U32>, U32.is_ge(b, a), Some{U32.sub(b, a)}, Some{0}), 1, Nil{}), Bool.pick(List<&2, A.CypherValue>, U32.is_ge(b, a), S.upto(R.runtime_list_drop(A.CypherValue, ws, a), 0, U32.sub(b, a)), Nil{}), walk_between(U32.is_ge(b, a), R.runtime_list_drop(A.CypherValue, ws, a), U32.sub(b, a)))

# --- slices: the bounds --------------------------------------------------------------

# the evaluator's bound for an integer bound, or for an omitted one (None):
# what E.slice_bound answers for the bound's value (E.slice_bound_of), and the
# bound the evaluator starts from
def bound(b: Maybe<&2, W.W64>) -> E.CypherSliceBound:
  match b:
    case None{}:
      E.slice_bound_omitted{}
    case Some{n}:
      E.slice_bound_of(n)

def norm_pick(c: Bool, -a: U32, -b: U32, -m: U32, -s: Bool) -> {E.slice_bound_normalize(Bool.pick(E.CypherSliceBound, c, E.slice_bound_negative{a}, E.slice_bound_positive{b}), m, s) == Bool.pick(U32, c, S.from_end(a, m), S.from_start(b, m)) : U32}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# the position of a bound in a list of m elements
def norm_eq(b: Maybe<&2, W.W64>, -m: U32, -s: Bool) -> {E.slice_bound_normalize(bound(b), m, s) == S.position(b, m, Bool.pick(U32, s, 0, m)) : U32}:
  match b:
    case None{}:
      {==}
    case Some{+n}:
      norm_pick(W.i64_is_neg(n), W.u32_saturated(W.i64_abs(n)), W.u32_saturated(n), m, s)

def not_null_pick(c: Bool, -a: U32, -b: U32) -> {False{} == E.slice_bound_is_null(Bool.pick(E.CypherSliceBound, c, E.slice_bound_negative{a}, E.slice_bound_positive{b})) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

def not_null(b: Maybe<&2, W.W64>) -> {False{} == E.slice_bound_is_null(bound(b)) : Bool}:
  match b:
    case None{}:
      {==}
    case Some{+n}:
      not_null_pick(W.i64_is_neg(n), W.u32_saturated(W.i64_abs(n)), W.u32_saturated(n))

# the slice once the list's length is known
def slice_sized(+ws: List<&2, A.CypherValue>, +start: Maybe<&2, W.W64>, +stop: Maybe<&2, W.W64>, +m: U32) -> {E.finish_slice_sized(A.cypher_list{ws}, bound(start), bound(stop), E.slice_bound_omitted{}, m) == R.eval_ok{A.cypher_list{S.between(ws, S.position(start, m, 0), S.position(stop, m, m))}} : R.CypherEval<A.CypherValue>}:
  %norm_eq(start, m, True{}) : {E.finish_slice_sized(A.cypher_list{ws}, bound(start), bound(stop), E.slice_bound_omitted{}, m) == R.eval_ok{A.cypher_list{S.between(ws, _, S.position(stop, m, m))}} : R.CypherEval<A.CypherValue>}
  %norm_eq(stop, m, False{}) : {E.finish_slice_sized(A.cypher_list{ws}, bound(start), bound(stop), E.slice_bound_omitted{}, m) == R.eval_ok{A.cypher_list{S.between(ws, E.slice_bound_normalize(bound(start), m, True{}), _)}} : R.CypherEval<A.CypherValue>}
  slice_between(ws, E.slice_bound_normalize(bound(start), m, True{}), E.slice_bound_normalize(bound(stop), m, False{}))

# a slice of any list
def slice_any(+ws: List<&2, A.CypherValue>, +start: Maybe<&2, W.W64>, +stop: Maybe<&2, W.W64>) -> {E.finish_slice_bound(A.cypher_list{ws}, bound(start), bound(stop), E.slice_bound_omitted{}) == R.eval_ok{A.cypher_list{S.between(ws, S.position(start, S.len(ws), 0), S.position(stop, S.len(ws), S.len(ws)))}} : R.CypherEval<A.CypherValue>}:
  %len_eq(ws) : {E.finish_slice_bound(A.cypher_list{ws}, bound(start), bound(stop), E.slice_bound_omitted{}) == R.eval_ok{A.cypher_list{S.between(ws, S.position(start, _, 0), S.position(stop, _, _))}} : R.CypherEval<A.CypherValue>}
  %not_null(start) : {Bool.pick(R.CypherEval<A.CypherValue>, Bool.or(_, Bool.or(E.slice_bound_is_null(bound(stop)), False{})), R.eval_ok{A.cypher_null{}}, E.finish_slice_sized(A.cypher_list{ws}, bound(start), bound(stop), E.slice_bound_omitted{}, R.runtime_list_length(A.CypherValue, ws))) == R.eval_ok{A.cypher_list{S.between(ws, S.position(start, R.runtime_list_length(A.CypherValue, ws), 0), S.position(stop, R.runtime_list_length(A.CypherValue, ws), R.runtime_list_length(A.CypherValue, ws)))}} : R.CypherEval<A.CypherValue>}
  %not_null(stop) : {Bool.pick(R.CypherEval<A.CypherValue>, Bool.or(False{}, Bool.or(_, False{})), R.eval_ok{A.cypher_null{}}, E.finish_slice_sized(A.cypher_list{ws}, bound(start), bound(stop), E.slice_bound_omitted{}, R.runtime_list_length(A.CypherValue, ws))) == R.eval_ok{A.cypher_list{S.between(ws, S.position(start, R.runtime_list_length(A.CypherValue, ws), 0), S.position(stop, R.runtime_list_length(A.CypherValue, ws), R.runtime_list_length(A.CypherValue, ws)))}} : R.CypherEval<A.CypherValue>}
  slice_sized(ws, start, stop, R.runtime_list_length(A.CypherValue, ws))

def pick_nil(c: Bool) -> {Bool.pick(List<&2, A.CypherValue>, c, Nil{}, Nil{}) == Nil{} : List<&2, A.CypherValue>}:
  match c:
    case True{}:
      {==}
    case False{}:
      {==}

# a slice of a list: of the empty list, the empty list
def slice_list(ws: List<&2, A.CypherValue>, +start: Maybe<&2, W.W64>, +stop: Maybe<&2, W.W64>) -> {E.finish_slice_bound(A.cypher_list{ws}, bound(start), bound(stop), E.slice_bound_omitted{}) == L.defined_as(S.v_slice(A.cypher_list{ws}, start, stop), E.finish_slice_bound(A.cypher_list{ws}, bound(start), bound(stop), E.slice_bound_omitted{})) : R.CypherEval<A.CypherValue>}:
  match ws:
    case Nil{}:
      %pick_nil(U32.is_ge(S.position(stop, 0, 0), S.position(start, 0, 0))) : {E.finish_slice_bound(A.cypher_list{Nil{}}, bound(start), bound(stop), E.slice_bound_omitted{}) == R.eval_ok{A.cypher_list{_}} : R.CypherEval<A.CypherValue>}
      slice_any(Nil{}, start, stop)
    case +w <> +rest:
      slice_any(w <> rest, start, stop)

# [[e[e1..e2]]], [[e[e1..]]], [[e[..e2]]]: the evaluator returns the value the
# semantics defines. start and stop are the bounds' integers, None{} for an
# omitted bound; the evaluator is given the bound it builds from each (bound).
def slice_value(+base: A.CypherValue, +start: Maybe<&2, W.W64>, +stop: Maybe<&2, W.W64>) -> {E.finish_slice_bound(base, bound(start), bound(stop), E.slice_bound_omitted{}) == L.defined_as(S.v_slice(base, start, stop), E.finish_slice_bound(base, bound(start), bound(stop), E.slice_bound_omitted{})) : R.CypherEval<A.CypherValue>}:
  match base:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{+x0}:
      {==}
    case A.cypher_integer{+x0}:
      {==}
    case A.cypher_float{+x0}:
      {==}
    case A.cypher_string{+x0}:
      {==}
    case A.cypher_bytes{+x0}:
      {==}
    case A.cypher_date{+x0}:
      {==}
    case A.cypher_time{+x0, +x1}:
      {==}
    case A.cypher_local_time{+x0}:
      {==}
    case A.cypher_local_datetime{+x0, +x1}:
      {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      {==}
    case A.cypher_duration{+x0}:
      {==}
    case A.cypher_point{+x0}:
      {==}
    case A.cypher_list{+ws}:
      slice_list(ws, start, stop)
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{+x0}:
      {==}
    case A.cypher_relationship{+x0}:
      {==}
    case A.cypher_path{+x0}:
      {==}

