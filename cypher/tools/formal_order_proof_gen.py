"""Writes FormalOrderProof.bend: the hand-written lemmas below as they are,
with the case analyses filled in (the 108 cases of by_sign_step, the 12 of
int_lt_go, and for each of <, <=, >, >= the 18 x 18 kinds of two values).

    python3 cypher/tools/formal_order_proof_gen.py cypher/FormalOrderProof.bend

Check with `bend cypher/FormalOrderProof.bend`.
"""
import sys
EV='R.CypherEval<A.CypherValue>'
vals=[('cypher_null',0),('cypher_bool',1),('cypher_integer',1),('cypher_float',1),('cypher_string',1),('cypher_bytes',1),('cypher_date',1),('cypher_time',2),('cypher_local_time',1),('cypher_local_datetime',2),('cypher_datetime',4),('cypher_duration',1),('cypher_point',1),('cypher_list',1),('cypher_map',1),('cypher_node',1),('cypher_relationship',1),('cypher_path',1)]
B=['True{}','False{}']; C=['LT{}','EQ{}','GT{}']

def by_sign_step():
    o=['# one more low bit (x, y; the top word has it clear) under by_sign',
       'def by_sign_step(ca: Cmp, cb: Cmp, c: Cmp, x: Bool, y: Bool) -> {by_sign(Cmp.is_ge(Word.cmp.fin(x, False{}, ca)), Cmp.is_ge(Word.cmp.fin(y, False{}, cb)), Word.cmp.fin(x, y, c)) == Word.cmp.fin(Bool.xor(x, False{}), Bool.xor(y, False{}), by_sign(Cmp.is_ge(ca), Cmp.is_ge(cb), c)) : Cmp}:',
       '  match ca cb c x y:']
    for a in C:
        for b in C:
            for c in C:
                for x in B:
                    for y in B:
                        o+=[f'    case {a} {b} {c} {x} {y}:','      {==}']
    return '\n'.join(o)

def int_lt_go():
    o=[]
    for a in B:
        for b in B:
            for c in C:
                o+=[f'    case {a} {b} {c}:','      {==}']
    return '\n'.join(o)

def pat(n,k,p):
    fs=[f'{p}{i}' for i in range(k)]
    return f"A.{n}{{{', '.join('+'+f for f in fs)}}}"

def value(name):
    o=[f'def {name}_value(+a: A.CypherValue, +b: A.CypherValue) -> {{E.apply_binary(A.binary_{name}{{}}, a, b) == L.defined_as(S.v_{name}(a, b), E.apply_binary(A.binary_{name}{{}}, a, b)) : {EV}}}:',
       '  match a b:']
    for n,k in vals:
        for m,j in vals:
            o.append(f'    case {pat(n,k,"x")} {pat(m,j,"y")}:')
            if n==m=='cypher_integer': o.append(f'      int_{name}_value(x0, y0)')
            elif n==m=='cypher_string': o.append(f'      str_{name}_value(x0, y0)')
            else: o.append('      {==}')
    return '\n'.join(o)

HAND='''# The ordering comparisons <, <=, >, >= of the evaluator against
# FormalOrder.bend's semantics: wherever the semantics defines the value of
# a comparison of two values, E.apply_binary returns it (lt_value, le_value,
# gt_value, ge_value, for all values, with no hypothesis).
#
# The evaluator computes a three-way order (W.i64_cmp on integers,
# R.runtime_string_compare on strings) and reads the answer off it; the
# semantics states a < b directly (by sign and unsigned halves on integers,
# lexicographically on strings), a <= b as "a < b or a = b", and > and >= with
# the operands exchanged. So the proof shows, for integers and for strings,
# that the three-way order is LT exactly when a < b, EQ exactly when a = b,
# and that exchanging the operands flips it (down to the bits of a U32, which
# is a Word of 32 Booleans, lowest first).
#
# This file is written by tools/formal_order_proof_gen.py (the case analyses
# over the 18 kinds of value at the end are generated).
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Word64.bend as W
import ./FormalLaws.bend as L
import ./FormalOrder.bend as S

# --- the order of the operands exchanged ---------------------------------------------

def flip(c: Cmp) -> Cmp:
  match c:
    case LT{}:
      GT{}
    case EQ{}:
      EQ{}
    case GT{}:
      LT{}

def word_flip_fin(c: Cmp, x: Bool, y: Bool) -> {flip(Word.cmp.fin(x, y, c)) == Word.cmp.fin(y, x, flip(c)) : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      match x y:
        case True{} True{}:
          {==}
        case True{} False{}:
          {==}
        case False{} True{}:
          {==}
        case False{} False{}:
          {==}
    case GT{}:
      {==}

def word_flip(+n: Nat, a: Word(n), b: Word(n)) -> {flip(Word.cmp(n, a, b)) == Word.cmp(n, b, a) : Cmp}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a b:
        case WCon{x, +at} WCon{y, +bt}:
          %word_flip(p, at, bt) : {flip(Word.cmp.fin(x, y, Word.cmp(p, at, bt))) == Word.cmp.fin(y, x, _) : Cmp}
          word_flip_fin(Word.cmp(p, at, bt), x, y)

def u32_flip(a: U32, b: U32) -> {flip(U32.cmp(a, b)) == U32.cmp(b, a) : Cmp}:
  match a b:
    case U32{x} U32{y}:
      word_flip(32n, x, y)

# --- equality survives flipping the same bits of both words ---------------------------

def eq_fin(x: Bool, y: Bool, same: Bool) -> Bool:
  Bool.and(same, Cmp.is_eq(Bool.cmp(x, y)))

def eq_fin_ok(c: Cmp, x: Bool, y: Bool) -> {eq_fin(x, y, Cmp.is_eq(c)) == Cmp.is_eq(Word.cmp.fin(x, y, c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def eq_fin_xor(c: Cmp, x: Bool, y: Bool, z: Bool) -> {Cmp.is_eq(Word.cmp.fin(Bool.xor(x, z), Bool.xor(y, z), c)) == eq_fin(x, y, Cmp.is_eq(c)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      match x y z:
        case True{} True{} True{}:
          {==}
        case True{} True{} False{}:
          {==}
        case True{} False{} True{}:
          {==}
        case True{} False{} False{}:
          {==}
        case False{} True{} True{}:
          {==}
        case False{} True{} False{}:
          {==}
        case False{} False{} True{}:
          {==}
        case False{} False{} False{}:
          {==}
    case GT{}:
      {==}

def word_xor_eq(+n: Nat, a: Word(n), b: Word(n), m: Word(n)) -> {Cmp.is_eq(Word.cmp(n, Word.xor(n, a, m), Word.xor(n, b, m))) == Cmp.is_eq(Word.cmp(n, a, b)) : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a b m:
        case WCon{+x, +at} WCon{+y, +bt} WCon{+z, +mt}:
          %eq_fin_ok(Word.cmp(p, at, bt), x, y) : {Cmp.is_eq(Word.cmp.fin(Bool.xor(x, z), Bool.xor(y, z), Word.cmp(p, Word.xor(p, at, mt), Word.xor(p, bt, mt)))) == _ : Bool}
          %word_xor_eq(p, at, bt, mt) : {Cmp.is_eq(Word.cmp.fin(Bool.xor(x, z), Bool.xor(y, z), Word.cmp(p, Word.xor(p, at, mt), Word.xor(p, bt, mt)))) == eq_fin(x, y, _) : Bool}
          eq_fin_xor(Word.cmp(p, Word.xor(p, at, mt), Word.xor(p, bt, mt)), x, y, z)

# --- signed order: the top bit flipped, then the unsigned order -----------------------

# the word of n bits with only the top one set
def top(n: Nat) -> Word(n):
  match n:
    case 0n:
      WNil{}
    case 1n+p:
      match p:
        case 0n:
          WCon{True{}, WNil{}}
        case 1n+q:
          WCon{False{}, top(1n+q)}

# the order of two signed numbers from their signs (negative: the top bit is
# set, the word is not below `top`) and the order of their words
def by_sign(a_negative: Bool, b_negative: Bool, c: Cmp) -> Cmp:
  match a_negative b_negative:
    case True{} False{}:
      LT{}
    case False{} True{}:
      GT{}
    case True{} True{}:
      c
    case False{} False{}:
      c

BY_SIGN_STEP

def word_signed(+p: Nat, a: Word(1n+p), b: Word(1n+p)) -> {by_sign(Cmp.is_ge(Word.cmp(1n+p, a, top(1n+p))), Cmp.is_ge(Word.cmp(1n+p, b, top(1n+p))), Word.cmp(1n+p, a, b)) == Word.cmp(1n+p, Word.xor(1n+p, a, top(1n+p)), Word.xor(1n+p, b, top(1n+p))) : Cmp}:
  match p:
    case 0n:
      match a b:
        case WCon{True{}, WNil{}} WCon{True{}, WNil{}}:
          {==}
        case WCon{True{}, WNil{}} WCon{False{}, WNil{}}:
          {==}
        case WCon{False{}, WNil{}} WCon{True{}, WNil{}}:
          {==}
        case WCon{False{}, WNil{}} WCon{False{}, WNil{}}:
          {==}
    case 1n+q:
      match a b:
        case WCon{+x, +at} WCon{+y, +bt}:
          %word_signed(q, at, bt) : {by_sign(Cmp.is_ge(Word.cmp.fin(x, False{}, Word.cmp(1n+q, at, top(1n+q)))), Cmp.is_ge(Word.cmp.fin(y, False{}, Word.cmp(1n+q, bt, top(1n+q)))), Word.cmp.fin(x, y, Word.cmp(1n+q, at, bt))) == Word.cmp.fin(Bool.xor(x, False{}), Bool.xor(y, False{}), _) : Cmp}
          by_sign_step(Word.cmp(1n+q, at, top(1n+q)), Word.cmp(1n+q, bt, top(1n+q)), Word.cmp(1n+q, at, bt), x, y)

# W.i32_cmp (the unsigned order of the words with the top bit flipped) is the
# order by sign, then by the words
def i32_signed(a: U32, b: U32) -> {by_sign(S.int_negative(a), S.int_negative(b), U32.cmp(a, b)) == W.i32_cmp(a, b) : Cmp}:
  match a b:
    case U32{x} U32{y}:
      word_signed(31n, x, y)

def i32_eq(a: U32, b: U32) -> {Cmp.is_eq(W.i32_cmp(a, b)) == Cmp.is_eq(U32.cmp(a, b)) : Bool}:
  match a b:
    case U32{x} U32{y}:
      word_xor_eq(32n, x, y, top(32n))

# --- integers: W.i64_cmp against int_lt and int_eq ------------------------------------

def int_lt_go(na: Bool, nb: Bool, h: Cmp, -al: U32, -bl: U32) -> {Cmp.is_lt(W.i64_cmp_go(by_sign(na, nb, h), al, bl)) == S.int_lt.signs(na, nb, Bool.or(Cmp.is_lt(h), Bool.and(Cmp.is_eq(h), U32.is_lt(al, bl)))) : Bool}:
  match na nb h:
INT_LT_GO

def int_lt_ok(a: W.W64, b: W.W64) -> {Cmp.is_lt(W.i64_cmp(a, b)) == S.int_lt(a, b) : Bool}:
  match a b:
    case W.W64{+ah, +al} W.W64{+bh, +bl}:
      %i32_signed(ah, bh) : {Cmp.is_lt(W.i64_cmp_go(_, al, bl)) == S.int_lt(W.W64{ah, al}, W.W64{bh, bl}) : Bool}
      int_lt_go(S.int_negative(ah), S.int_negative(bh), U32.cmp(ah, bh), al, bl)

def int_eq_go(c: Cmp, -al: U32, -bl: U32) -> {Cmp.is_eq(W.i64_cmp_go(c, al, bl)) == Bool.and(Cmp.is_eq(c), U32.is_eq(al, bl)) : Bool}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def int_eq_ok(a: W.W64, b: W.W64) -> {Cmp.is_eq(W.i64_cmp(a, b)) == S.int_eq(a, b) : Bool}:
  match a b:
    case W.W64{+ah, +al} W.W64{+bh, +bl}:
      %i32_eq(ah, bh) : {Cmp.is_eq(W.i64_cmp(W.W64{ah, al}, W.W64{bh, bl})) == Bool.and(_, U32.is_eq(al, bl)) : Bool}
      int_eq_go(W.i32_cmp(ah, bh), al, bl)

def int_flip_go(c: Cmp, al: U32, bl: U32) -> {flip(W.i64_cmp_go(c, al, bl)) == W.i64_cmp_go(flip(c), bl, al) : Cmp}:
  match c:
    case LT{}:
      {==}
    case EQ{}:
      u32_flip(al, bl)
    case GT{}:
      {==}

def int_flip(a: W.W64, b: W.W64) -> {flip(W.i64_cmp(a, b)) == W.i64_cmp(b, a) : Cmp}:
  match a b:
    case W.W64{+ah, +al} W.W64{+bh, +bl}:
      %u32_flip(U32.xor(ah, 2147483648), U32.xor(bh, 2147483648)) : {flip(W.i64_cmp(W.W64{ah, al}, W.W64{bh, bl})) == W.i64_cmp_go(_, bl, al) : Cmp}
      int_flip_go(W.i32_cmp(ah, bh), al, bl)

# --- strings: R.runtime_string_compare against str_lt and String.eq -------------------

# the evaluator's step on two first characters in the order k and the rest
# of the strings in the order r
def str_step(+k: Cmp, r: Cmp) -> Cmp:
  Bool.pick(Cmp, Cmp.is_lt(k), LT{}, Bool.pick(Cmp, Cmp.is_eq(k), r, GT{}))

def str_lt_go(k: Cmp, -r: Cmp) -> {Cmp.is_lt(str_step(k, r)) == Bool.or(Cmp.is_lt(k), Bool.and(Cmp.is_eq(k), Cmp.is_lt(r))) : Bool}:
  match k:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def str_lt_ok(a: String, b: String) -> {Cmp.is_lt(R.runtime_string_compare(a, b)) == S.str_lt(a, b) : Bool}:
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{d, t}:
      {==}
    case SCon{c, s} SNil{}:
      {==}
    case SCon{Chr{+c}, +s} SCon{Chr{+d}, +t}:
      %str_lt_ok(s, t) : {Cmp.is_lt(str_step(U32.cmp(c, d), R.runtime_string_compare(s, t))) == Bool.or(U32.is_lt(c, d), Bool.and(U32.is_eq(c, d), _)) : Bool}
      str_lt_go(U32.cmp(c, d), R.runtime_string_compare(s, t))

def str_eq_go(k: Cmp, -s: String, -t: String, ih: {Cmp.is_eq(R.runtime_string_compare(s, t)) == String.eq(s, t) : Bool}) -> {Cmp.is_eq(str_step(k, R.runtime_string_compare(s, t))) == String.eq.go(s, t, Cmp.is_eq(k)) : Bool}:
  match k:
    case LT{}:
      {==}
    case EQ{}:
      ih
    case GT{}:
      {==}

def str_eq_ok(a: String, b: String) -> {Cmp.is_eq(R.runtime_string_compare(a, b)) == String.eq(a, b) : Bool}:
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{d, t}:
      {==}
    case SCon{c, s} SNil{}:
      {==}
    case SCon{Chr{c}, +s} SCon{Chr{d}, +t}:
      str_eq_go(U32.cmp(c, d), s, t, str_eq_ok(s, t))

def str_flip_go(k: Cmp, r: Cmp) -> {flip(str_step(k, r)) == str_step(flip(k), flip(r)) : Cmp}:
  match k:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def str_flip(a: String, b: String) -> {flip(R.runtime_string_compare(a, b)) == R.runtime_string_compare(b, a) : Cmp}:
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{d, t}:
      {==}
    case SCon{c, s} SNil{}:
      {==}
    case SCon{Chr{+c}, +s} SCon{Chr{+d}, +t}:
      %str_flip(s, t) : {flip(str_step(U32.cmp(c, d), R.runtime_string_compare(s, t))) == str_step(U32.cmp(d, c), _) : Cmp}
      %u32_flip(c, d) : {flip(str_step(U32.cmp(c, d), R.runtime_string_compare(s, t))) == str_step(_, flip(R.runtime_string_compare(s, t))) : Cmp}
      str_flip_go(U32.cmp(c, d), R.runtime_string_compare(s, t))

# --- the evaluator on two scalars in the order o ---------------------------------------

# what E.apply_comparison computes for two non-null scalars that
# R.compare_values puts in the order o (neither is NaN)
def ev(+op: A.CypherBinaryOp, +o: Cmp) -> R.CypherEval<A.CypherValue>:
  E.apply_comparison3(op, E.cmp3_order{o})

def ok(b: Bool) -> R.CypherEval<A.CypherValue>:
  R.eval_ok{A.cypher_bool{b}}

def lt_o(o: Cmp) -> {ev(A.binary_lt{}, o) == ok(Cmp.is_lt(o)) : R.CypherEval<A.CypherValue>}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def le_o(o: Cmp) -> {ev(A.binary_le{}, o) == ok(Bool.or(Cmp.is_lt(o), Cmp.is_eq(o))) : R.CypherEval<A.CypherValue>}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def gt_o(o: Cmp) -> {ev(A.binary_gt{}, o) == ok(Cmp.is_lt(flip(o))) : R.CypherEval<A.CypherValue>}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

def ge_o(o: Cmp) -> {ev(A.binary_ge{}, o) == ok(Bool.or(Cmp.is_lt(flip(o)), Cmp.is_eq(flip(o)))) : R.CypherEval<A.CypherValue>}:
  match o:
    case LT{}:
      {==}
    case EQ{}:
      {==}
    case GT{}:
      {==}

# --- integers and strings under each operator -------------------------------------------

def int_lt_value(+x: W.W64, +y: W.W64) -> {E.apply_binary(A.binary_lt{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(S.int_lt(x, y)) : R.CypherEval<A.CypherValue>}:
  %int_lt_ok(x, y) : {E.apply_binary(A.binary_lt{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(_) : R.CypherEval<A.CypherValue>}
  lt_o(W.i64_cmp(x, y))

def int_le_value(+x: W.W64, +y: W.W64) -> {E.apply_binary(A.binary_le{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(Bool.or(S.int_lt(x, y), S.int_eq(x, y))) : R.CypherEval<A.CypherValue>}:
  %int_lt_ok(x, y) : {E.apply_binary(A.binary_le{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(Bool.or(_, S.int_eq(x, y))) : R.CypherEval<A.CypherValue>}
  %int_eq_ok(x, y) : {E.apply_binary(A.binary_le{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(Bool.or(Cmp.is_lt(W.i64_cmp(x, y)), _)) : R.CypherEval<A.CypherValue>}
  le_o(W.i64_cmp(x, y))

def int_gt_value(+x: W.W64, +y: W.W64) -> {E.apply_binary(A.binary_gt{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(S.int_lt(y, x)) : R.CypherEval<A.CypherValue>}:
  %int_lt_ok(y, x) : {E.apply_binary(A.binary_gt{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(_) : R.CypherEval<A.CypherValue>}
  %int_flip(x, y) : {E.apply_binary(A.binary_gt{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(Cmp.is_lt(_)) : R.CypherEval<A.CypherValue>}
  gt_o(W.i64_cmp(x, y))

def int_ge_value(+x: W.W64, +y: W.W64) -> {E.apply_binary(A.binary_ge{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(Bool.or(S.int_lt(y, x), S.int_eq(y, x))) : R.CypherEval<A.CypherValue>}:
  %int_lt_ok(y, x) : {E.apply_binary(A.binary_ge{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(Bool.or(_, S.int_eq(y, x))) : R.CypherEval<A.CypherValue>}
  %int_eq_ok(y, x) : {E.apply_binary(A.binary_ge{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(Bool.or(Cmp.is_lt(W.i64_cmp(y, x)), _)) : R.CypherEval<A.CypherValue>}
  %int_flip(x, y) : {E.apply_binary(A.binary_ge{}, A.cypher_integer{x}, A.cypher_integer{y}) == ok(Bool.or(Cmp.is_lt(_), Cmp.is_eq(_))) : R.CypherEval<A.CypherValue>}
  ge_o(W.i64_cmp(x, y))

def str_lt_value(+x: String, +y: String) -> {E.apply_binary(A.binary_lt{}, A.cypher_string{x}, A.cypher_string{y}) == ok(S.str_lt(x, y)) : R.CypherEval<A.CypherValue>}:
  %str_lt_ok(x, y) : {E.apply_binary(A.binary_lt{}, A.cypher_string{x}, A.cypher_string{y}) == ok(_) : R.CypherEval<A.CypherValue>}
  lt_o(R.runtime_string_compare(x, y))

def str_le_value(+x: String, +y: String) -> {E.apply_binary(A.binary_le{}, A.cypher_string{x}, A.cypher_string{y}) == ok(Bool.or(S.str_lt(x, y), String.eq(x, y))) : R.CypherEval<A.CypherValue>}:
  %str_lt_ok(x, y) : {E.apply_binary(A.binary_le{}, A.cypher_string{x}, A.cypher_string{y}) == ok(Bool.or(_, String.eq(x, y))) : R.CypherEval<A.CypherValue>}
  %str_eq_ok(x, y) : {E.apply_binary(A.binary_le{}, A.cypher_string{x}, A.cypher_string{y}) == ok(Bool.or(Cmp.is_lt(R.runtime_string_compare(x, y)), _)) : R.CypherEval<A.CypherValue>}
  le_o(R.runtime_string_compare(x, y))

def str_gt_value(+x: String, +y: String) -> {E.apply_binary(A.binary_gt{}, A.cypher_string{x}, A.cypher_string{y}) == ok(S.str_lt(y, x)) : R.CypherEval<A.CypherValue>}:
  %str_lt_ok(y, x) : {E.apply_binary(A.binary_gt{}, A.cypher_string{x}, A.cypher_string{y}) == ok(_) : R.CypherEval<A.CypherValue>}
  %str_flip(x, y) : {E.apply_binary(A.binary_gt{}, A.cypher_string{x}, A.cypher_string{y}) == ok(Cmp.is_lt(_)) : R.CypherEval<A.CypherValue>}
  gt_o(R.runtime_string_compare(x, y))

def str_ge_value(+x: String, +y: String) -> {E.apply_binary(A.binary_ge{}, A.cypher_string{x}, A.cypher_string{y}) == ok(Bool.or(S.str_lt(y, x), String.eq(y, x))) : R.CypherEval<A.CypherValue>}:
  %str_lt_ok(y, x) : {E.apply_binary(A.binary_ge{}, A.cypher_string{x}, A.cypher_string{y}) == ok(Bool.or(_, String.eq(y, x))) : R.CypherEval<A.CypherValue>}
  %str_eq_ok(y, x) : {E.apply_binary(A.binary_ge{}, A.cypher_string{x}, A.cypher_string{y}) == ok(Bool.or(Cmp.is_lt(R.runtime_string_compare(y, x)), _)) : R.CypherEval<A.CypherValue>}
  %str_flip(x, y) : {E.apply_binary(A.binary_ge{}, A.cypher_string{x}, A.cypher_string{y}) == ok(Bool.or(Cmp.is_lt(_), Cmp.is_eq(_))) : R.CypherEval<A.CypherValue>}
  ge_o(R.runtime_string_compare(x, y))

# --- every pair of values ---------------------------------------------------------------
'''

hand=HAND
hand=hand.replace('BY_SIGN_STEP', by_sign_step()).replace('INT_LT_GO', int_lt_go())
out=hand+'\n'+'\n\n'.join(value(n) for n in ['lt','le','gt','ge'])+'\n'
open(sys.argv[1],'w').write(out)
