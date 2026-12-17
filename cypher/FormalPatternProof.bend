# The proof of FormalPatternLaws.bend's laws, written by
# tools/formal_pattern_gen.py: see there for its plan.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Word64.bend as W
import ./ExprEval.bend as E
import ./PatternEval.bend as PE
import ./PatternExprEval.bend as PX
import ./Formal.bend as F
import ./FormalIndex.bend as FI
import ./FormalLaws.bend as L
import ./FormalProof.bend as P
import ./FormalPatternLaws.bend as PL

# --- t has every value s has: {t == either(s, t)} -------------------------------------

def same(m: Maybe<&2, A.CypherValue>) -> {m == F.either(m, m) : Maybe<&2, A.CypherValue>}:
  match m:
    case None{}:
      {==}
    case Some{v}:
      {==}

def choose(m: Maybe<&2, A.CypherValue>, x: Maybe<&2, A.CypherValue>, y: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match m:
    case None{}:
      x
    case Some{v}:
      y

def absurd(-v: A.CypherValue, -x: Maybe<&2, A.CypherValue>, -y: Maybe<&2, A.CypherValue>, h: {None{} == Some{v} : Maybe<&2, A.CypherValue>}) -> {x == y : Maybe<&2, A.CypherValue>}:
  Equal.cong(Maybe<&2, A.CypherValue>, Maybe<&2, A.CypherValue>, m => choose(m, x, y), None{}, Some{v}, h)

# what has no value keeps none
def none_of(s: Maybe<&2, A.CypherValue>, h: {None{} == F.either(s, None{}) : Maybe<&2, A.CypherValue>}) -> {s == None{} : Maybe<&2, A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{+v}:
      absurd(v, Some{v}, None{}, h)

# --- each rule keeps the values its operands keep ----------------------------------------

def mono_not(+s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}) -> {F.on1(t1, F.v_not) == F.either(F.on1(s1, F.v_not), F.on1(t1, F.v_not)) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.on1(_, F.v_not) == F.either(F.on1(Some{v1}, F.v_not), F.on1(_, F.v_not)) : Maybe<&2, A.CypherValue>}
      same(F.on1(Some{v1}, F.v_not))

def mono_key(+name: String, +s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}) -> {F.on1(t1, v => F.v_key(v, name)) == F.either(F.on1(s1, v => F.v_key(v, name)), F.on1(t1, v => F.v_key(v, name))) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.on1(_, v => F.v_key(v, name)) == F.either(F.on1(Some{v1}, v => F.v_key(v, name)), F.on1(_, v => F.v_key(v, name))) : Maybe<&2, A.CypherValue>}
      same(F.on1(Some{v1}, v => F.v_key(v, name)))

def mono_index(+s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, +t2: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}, h2: {t2 == F.either(s2, t2) : Maybe<&2, A.CypherValue>}) -> {F.on2(FI.v_index, t1, t2) == F.either(F.on2(FI.v_index, s1, s2), F.on2(FI.v_index, t1, t2)) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      match s2:
        case None{}:
          {==}
        case Some{+v2}:
          %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.on2(FI.v_index, _, t2) == F.either(F.on2(FI.v_index, Some{v1}, Some{v2}), F.on2(FI.v_index, _, t2)) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, t2, Some{v2}, h2) : {F.on2(FI.v_index, Some{v1}, _) == F.either(F.on2(FI.v_index, Some{v1}, Some{v2}), F.on2(FI.v_index, Some{v1}, _)) : Maybe<&2, A.CypherValue>}
          same(F.on2(FI.v_index, Some{v1}, Some{v2}))

def mono_cons(+s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, +t2: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}, h2: {t2 == F.either(s2, t2) : Maybe<&2, A.CypherValue>}) -> {F.v_cons(t1, t2) == F.either(F.v_cons(s1, s2), F.v_cons(t1, t2)) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      match s2:
        case None{}:
          {==}
        case Some{+v2}:
          %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.v_cons(_, t2) == F.either(F.v_cons(Some{v1}, Some{v2}), F.v_cons(_, t2)) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, t2, Some{v2}, h2) : {F.v_cons(Some{v1}, _) == F.either(F.v_cons(Some{v1}, Some{v2}), F.v_cons(Some{v1}, _)) : Maybe<&2, A.CypherValue>}
          same(F.v_cons(Some{v1}, Some{v2}))

def mono_put(+key: String, +s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, +t2: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}, h2: {t2 == F.either(s2, t2) : Maybe<&2, A.CypherValue>}) -> {F.v_put(key, t1, t2) == F.either(F.v_put(key, s1, s2), F.v_put(key, t1, t2)) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      match s2:
        case None{}:
          {==}
        case Some{+v2}:
          %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.v_put(key, _, t2) == F.either(F.v_put(key, Some{v1}, Some{v2}), F.v_put(key, _, t2)) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, t2, Some{v2}, h2) : {F.v_put(key, Some{v1}, _) == F.either(F.v_put(key, Some{v1}, Some{v2}), F.v_put(key, Some{v1}, _)) : Maybe<&2, A.CypherValue>}
          same(F.v_put(key, Some{v1}, Some{v2}))

def mono_call(+name: String, +distinct: Bool, +db: R.CypherDatabase, +s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}) -> {F.fn_of(name, distinct, db, t1) == F.either(F.fn_of(name, distinct, db, s1), F.fn_of(name, distinct, db, t1)) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.fn_of(name, distinct, db, _) == F.either(F.fn_of(name, distinct, db, Some{v1}), F.fn_of(name, distinct, db, _)) : Maybe<&2, A.CypherValue>}
      same(F.fn_of(name, distinct, db, Some{v1}))

def mono_slice_nn(+s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}) -> {F.sl(t1, Some{None{}}, Some{None{}}) == F.either(F.sl(s1, Some{None{}}, Some{None{}}), F.sl(t1, Some{None{}}, Some{None{}})) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.sl(_, Some{None{}}, Some{None{}}) == F.either(F.sl(Some{v1}, Some{None{}}, Some{None{}}), F.sl(_, Some{None{}}, Some{None{}})) : Maybe<&2, A.CypherValue>}
      same(F.sl(Some{v1}, Some{None{}}, Some{None{}}))

def mono_slice_ns(+s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, +t2: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}, h2: {t2 == F.either(s2, t2) : Maybe<&2, A.CypherValue>}) -> {F.sl(t1, Some{None{}}, F.int_of(t2)) == F.either(F.sl(s1, Some{None{}}, F.int_of(s2)), F.sl(t1, Some{None{}}, F.int_of(t2))) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      match s2:
        case None{}:
          {==}
        case Some{+v2}:
          %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.sl(_, Some{None{}}, F.int_of(t2)) == F.either(F.sl(Some{v1}, Some{None{}}, F.int_of(Some{v2})), F.sl(_, Some{None{}}, F.int_of(t2))) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, t2, Some{v2}, h2) : {F.sl(Some{v1}, Some{None{}}, F.int_of(_)) == F.either(F.sl(Some{v1}, Some{None{}}, F.int_of(Some{v2})), F.sl(Some{v1}, Some{None{}}, F.int_of(_))) : Maybe<&2, A.CypherValue>}
          same(F.sl(Some{v1}, Some{None{}}, F.int_of(Some{v2})))

def mono_slice_sn(+s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, +t2: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}, h2: {t2 == F.either(s2, t2) : Maybe<&2, A.CypherValue>}) -> {F.sl(t1, F.int_of(t2), Some{None{}}) == F.either(F.sl(s1, F.int_of(s2), Some{None{}}), F.sl(t1, F.int_of(t2), Some{None{}})) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      match s2:
        case None{}:
          {==}
        case Some{+v2}:
          %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.sl(_, F.int_of(t2), Some{None{}}) == F.either(F.sl(Some{v1}, F.int_of(Some{v2}), Some{None{}}), F.sl(_, F.int_of(t2), Some{None{}})) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, t2, Some{v2}, h2) : {F.sl(Some{v1}, F.int_of(_), Some{None{}}) == F.either(F.sl(Some{v1}, F.int_of(Some{v2}), Some{None{}}), F.sl(Some{v1}, F.int_of(_), Some{None{}})) : Maybe<&2, A.CypherValue>}
          same(F.sl(Some{v1}, F.int_of(Some{v2}), Some{None{}}))

def slice_none(+b: A.CypherValue, +s: A.CypherValue) -> {F.sl(Some{b}, F.int_of(Some{s}), F.int_of(None{})) == None{} : Maybe<&2, A.CypherValue>}:
  match s:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{True{}}:
      {==}
    case A.cypher_bool{False{}}:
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
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{+x0}:
      {==}
    case A.cypher_relationship{+x0}:
      {==}
    case A.cypher_path{+x0}:
      {==}

def mono_slice_ss(+s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, +t2: Maybe<&2, A.CypherValue>, +s3: Maybe<&2, A.CypherValue>, +t3: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}, h2: {t2 == F.either(s2, t2) : Maybe<&2, A.CypherValue>}, h3: {t3 == F.either(s3, t3) : Maybe<&2, A.CypherValue>}) -> {F.sl(t1, F.int_of(t2), F.int_of(t3)) == F.either(F.sl(s1, F.int_of(s2), F.int_of(s3)), F.sl(t1, F.int_of(t2), F.int_of(t3))) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      match s2:
        case None{}:
          {==}
        case Some{+v2}:
          match s3:
            case None{}:
              %Equal.sym(Maybe<&2, A.CypherValue>, F.sl(Some{v1}, F.int_of(Some{v2}), F.int_of(None{})), None{}, slice_none(v1, v2)) : {F.sl(t1, F.int_of(t2), F.int_of(t3)) == F.either(_, F.sl(t1, F.int_of(t2), F.int_of(t3))) : Maybe<&2, A.CypherValue>}
              {==}
            case Some{+v3}:
              %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.sl(_, F.int_of(t2), F.int_of(t3)) == F.either(F.sl(Some{v1}, F.int_of(Some{v2}), F.int_of(Some{v3})), F.sl(_, F.int_of(t2), F.int_of(t3))) : Maybe<&2, A.CypherValue>}
              %Equal.sym(Maybe<&2, A.CypherValue>, t2, Some{v2}, h2) : {F.sl(Some{v1}, F.int_of(_), F.int_of(t3)) == F.either(F.sl(Some{v1}, F.int_of(Some{v2}), F.int_of(Some{v3})), F.sl(Some{v1}, F.int_of(_), F.int_of(t3))) : Maybe<&2, A.CypherValue>}
              %Equal.sym(Maybe<&2, A.CypherValue>, t3, Some{v3}, h3) : {F.sl(Some{v1}, F.int_of(Some{v2}), F.int_of(_)) == F.either(F.sl(Some{v1}, F.int_of(Some{v2}), F.int_of(Some{v3})), F.sl(Some{v1}, F.int_of(Some{v2}), F.int_of(_))) : Maybe<&2, A.CypherValue>}
              same(F.sl(Some{v1}, F.int_of(Some{v2}), F.int_of(Some{v3})))

def binary_none1(op: A.CypherBinaryOp, b: Maybe<&2, A.CypherValue>) -> {F.binary_of(op, None{}, b) == None{} : Maybe<&2, A.CypherValue>}:
  match op:
    case A.binary_or{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_xor{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_and{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_eq{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_neq{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_lt{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_le{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_gt{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_ge{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_in{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_starts_with{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_ends_with{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_contains{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_add{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_sub{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_mul{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_div{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_mod{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_pow{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_is_null{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_is_not_null{}:
      match b:
        case None{}:
          {==}
        case Some{v}:
          {==}

def binary_none2(op: A.CypherBinaryOp, a: Maybe<&2, A.CypherValue>) -> {F.binary_of(op, a, None{}) == None{} : Maybe<&2, A.CypherValue>}:
  match op:
    case A.binary_or{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_xor{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_and{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_eq{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_neq{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_lt{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_le{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_gt{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_ge{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_in{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_starts_with{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_ends_with{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_contains{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_add{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_sub{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_mul{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_div{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_mod{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_pow{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_is_null{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}
    case A.binary_is_not_null{}:
      match a:
        case None{}:
          {==}
        case Some{v}:
          {==}

def mono_binary(+op: A.CypherBinaryOp, +s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, +t2: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}, h2: {t2 == F.either(s2, t2) : Maybe<&2, A.CypherValue>}) -> {F.binary_of(op, t1, t2) == F.either(F.binary_of(op, s1, s2), F.binary_of(op, t1, t2)) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      %Equal.sym(Maybe<&2, A.CypherValue>, F.binary_of(op, None{}, s2), None{}, binary_none1(op, s2)) : {F.binary_of(op, t1, t2) == F.either(_, F.binary_of(op, t1, t2)) : Maybe<&2, A.CypherValue>}
      {==}
    case Some{+v1}:
      match s2:
        case None{}:
          %Equal.sym(Maybe<&2, A.CypherValue>, F.binary_of(op, Some{v1}, None{}), None{}, binary_none2(op, Some{v1})) : {F.binary_of(op, t1, t2) == F.either(_, F.binary_of(op, t1, t2)) : Maybe<&2, A.CypherValue>}
          {==}
        case Some{+v2}:
          %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.binary_of(op, _, t2) == F.either(F.binary_of(op, Some{v1}, Some{v2}), F.binary_of(op, _, t2)) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, t2, Some{v2}, h2) : {F.binary_of(op, Some{v1}, _) == F.either(F.binary_of(op, Some{v1}, Some{v2}), F.binary_of(op, Some{v1}, _)) : Maybe<&2, A.CypherValue>}
          same(F.binary_of(op, Some{v1}, Some{v2}))

def case_none2(+c: A.CypherValue, r: Maybe<&2, A.CypherValue>) -> {F.case_of(Some{c}, None{}, r) == None{} : Maybe<&2, A.CypherValue>}:
  match c:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{True{}}:
      {==}
    case A.cypher_bool{False{}}:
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
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{+x0}:
      {==}
    case A.cypher_relationship{+x0}:
      {==}
    case A.cypher_path{+x0}:
      {==}

def case_none3(+c: A.CypherValue, +t: A.CypherValue) -> {F.case_of(Some{c}, Some{t}, None{}) == None{} : Maybe<&2, A.CypherValue>}:
  match c:
    case A.cypher_null{}:
      {==}
    case A.cypher_bool{True{}}:
      {==}
    case A.cypher_bool{False{}}:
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
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      {==}
    case A.cypher_node{+x0}:
      {==}
    case A.cypher_relationship{+x0}:
      {==}
    case A.cypher_path{+x0}:
      {==}

def mono_case(+s1: Maybe<&2, A.CypherValue>, +t1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, +t2: Maybe<&2, A.CypherValue>, +s3: Maybe<&2, A.CypherValue>, +t3: Maybe<&2, A.CypherValue>, h1: {t1 == F.either(s1, t1) : Maybe<&2, A.CypherValue>}, h2: {t2 == F.either(s2, t2) : Maybe<&2, A.CypherValue>}, h3: {t3 == F.either(s3, t3) : Maybe<&2, A.CypherValue>}) -> {F.case_of(t1, t2, t3) == F.either(F.case_of(s1, s2, s3), F.case_of(t1, t2, t3)) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{+v1}:
      match s2:
        case None{}:
          %Equal.sym(Maybe<&2, A.CypherValue>, F.case_of(Some{v1}, None{}, s3), None{}, case_none2(v1, s3)) : {F.case_of(t1, t2, t3) == F.either(_, F.case_of(t1, t2, t3)) : Maybe<&2, A.CypherValue>}
          {==}
        case Some{+v2}:
          match s3:
            case None{}:
              %Equal.sym(Maybe<&2, A.CypherValue>, F.case_of(Some{v1}, Some{v2}, None{}), None{}, case_none3(v1, v2)) : {F.case_of(t1, t2, t3) == F.either(_, F.case_of(t1, t2, t3)) : Maybe<&2, A.CypherValue>}
              {==}
            case Some{+v3}:
              %Equal.sym(Maybe<&2, A.CypherValue>, t1, Some{v1}, h1) : {F.case_of(_, t2, t3) == F.either(F.case_of(Some{v1}, Some{v2}, Some{v3}), F.case_of(_, t2, t3)) : Maybe<&2, A.CypherValue>}
              %Equal.sym(Maybe<&2, A.CypherValue>, t2, Some{v2}, h2) : {F.case_of(Some{v1}, _, t3) == F.either(F.case_of(Some{v1}, Some{v2}, Some{v3}), F.case_of(Some{v1}, _, t3)) : Maybe<&2, A.CypherValue>}
              %Equal.sym(Maybe<&2, A.CypherValue>, t3, Some{v3}, h3) : {F.case_of(Some{v1}, Some{v2}, _) == F.either(F.case_of(Some{v1}, Some{v2}, Some{v3}), F.case_of(Some{v1}, Some{v2}, _)) : Maybe<&2, A.CypherValue>}
              same(F.case_of(Some{v1}, Some{v2}, Some{v3}))

# a call's arguments' values are those of a list literal of them
def args_list(+name: String, +distinct: Bool, xs: List<&2, A.CypherExpr>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> {F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, None{}) == F.sem(A.expr_list{xs}, db, u) : Maybe<&2, A.CypherValue>}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      %args_list(name, distinct, rest, db, u) : {F.v_cons(F.sem(x, db, u), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, None{})) == F.v_cons(F.sem(x, db, u), _) : Maybe<&2, A.CypherValue>}
      {==}

def call_value(+name: String, +distinct: Bool, +xs: List<&2, A.CypherExpr>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +pats: Maybe<&2, List<&2, R.CypherBinding>>) -> {F.sem_go(A.expr_function{name, xs, distinct}, False{}, db, u, pats) == F.fn_of(name, distinct, db, F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, pats)) : Maybe<&2, A.CypherValue>}:
  match xs:
    case Nil{}:
      {==}
    case x <> rest:
      {==}

# --- the rewriting: what subst_go answers for an expression -----------------------------

def rewrite(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +m: Maybe<&2, A.CypherExpr>, db: R.CypherDatabase, u: List<&2, R.CypherBinding>, p: List<&2, R.CypherBinding>) -> R.CypherEval<Maybe<&2, A.CypherExpr>>:
  PX.subst_go(~hook, m, 1n, Nil{}, m, PX.subst_walk{Nil{}}, PX.subst_context{db, u, p})

# the value of the expression e becomes (None{}: e as it is), read without patterns
def val(r: R.CypherEval<Maybe<&2, A.CypherExpr>>, e: A.CypherExpr, db: R.CypherDatabase, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match r:
    case R.eval_error{error}:
      None{}
    case R.eval_ok{new}:
      F.sem(PX.replaced(new, e), db, u)

# a pattern becomes the literal of its truth
def pattern_val(m: R.CypherEval<List<&2, List<&2, R.CypherBinding>>>, +e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> {val(PX.subst_literal(R.eval_bind(List<&2, List<&2, R.CypherBinding>>, A.CypherValue, m, rows => R.eval_ok{PX.matches_bool(rows)})), e, db, u) == F.either(F.has_match_in(m), val(PX.subst_literal(R.eval_bind(List<&2, List<&2, R.CypherBinding>>, A.CypherValue, m, rows => R.eval_ok{PX.matches_bool(rows)})), e, db, u)) : Maybe<&2, A.CypherValue>}:
  match m:
    case R.eval_error{error}:
      {==}
    case R.eval_ok{rows}:
      match rows:
        case Nil{}:
          {==}
        case row <> rest:
          {==}

# the children's answers together: the new children, if none is an error
def both(r: R.CypherEval<Maybe<&2, A.CypherExpr>>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>) -> Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>:
  match r:
    case R.eval_error{error}:
      None{}
    case R.eval_ok{new}:
      match m:
        case None{}:
          None{}
        case Some{more}:
          Some{new <> more}

def together(rs: List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>) -> Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>:
  match rs:
    case Nil{}:
      Some{Nil{}}
    case r <> rest:
      both(r, together(rest))

# an expression's value once its children are those (new: the first ones, the last first)
def with_children(+e: A.CypherExpr, +new: List<&2, Maybe<&2, A.CypherExpr>>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, db: R.CypherDatabase, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match m:
    case None{}:
      None{}
    case Some{us}:
      F.sem(PX.expr_replacing(e, List.reverse.go(&2, Maybe<&2, A.CypherExpr>, new, us)), db, u)

def with_first(+e: A.CypherExpr, +new: List<&2, Maybe<&2, A.CypherExpr>>, +child: Maybe<&2, A.CypherExpr>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> {with_children(e, child <> new, m, db, u) == with_children(e, new, both(R.eval_ok{child}, m), db, u) : Maybe<&2, A.CypherValue>}:
  match m:
    case None{}:
      {==}
    case Some{us}:
      {==}

def rebuilt_val(+e: A.CypherExpr, rs: List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>, +new: List<&2, Maybe<&2, A.CypherExpr>>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> {val(PX.subst_rebuilt(Some{e}, rs, new), e, db, u) == with_children(e, new, together(rs), db, u) : Maybe<&2, A.CypherValue>}:
  match rs:
    case Nil{}:
      {==}
    case R.eval_error{error} <> rest:
      {==}
    case R.eval_ok{+child} <> +rest:
      Equal.trans(Maybe<&2, A.CypherValue>, val(PX.subst_rebuilt(Some{e}, rest, child <> new), e, db, u), with_children(e, child <> new, together(rest), db, u), with_children(e, new, both(R.eval_ok{child}, together(rest)), db, u), rebuilt_val(e, rest, child <> new, db, u), with_first(e, new, child, together(rest), db, u))

def item_kids(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, xs: List<&2, A.CypherExpr>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>:
  match xs:
    case Nil{}:
      Nil{}
    case +x <> rest:
      rewrite(~hook, Some{x}, db, u, p) <> item_kids(~hook, rest, db, u, p)

def entry_kids(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, xs: List<&2, A.CypherMapEntryExpr>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>:
  match xs:
    case Nil{}:
      Nil{}
    case A.cypher_map_entry_expr{key, +x} <> rest:
      rewrite(~hook, Some{x}, db, u, p) <> entry_kids(~hook, rest, db, u, p)

def branch_kids(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, xs: List<&2, A.CypherCaseBranch>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>:
  match xs:
    case Nil{}:
      Nil{}
    case A.cypher_case_branch{+copy, +when, +then} <> rest:
      rewrite(~hook, copy, db, u, p) <> rewrite(~hook, Some{when}, db, u, p) <> rewrite(~hook, Some{then}, db, u, p) <> branch_kids(~hook, rest, db, u, p)

def list_walk(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, xs: List<&2, A.CypherExpr>, +whole: Maybe<&2, A.CypherExpr>, +done: List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> {PX.subst_go(~hook, Some{A.expr_list{xs}}, 1n, Nil{}, whole, PX.subst_walk{done}, PX.subst_context{db, u, p}) == PX.subst_rebuilt(whole, List.reverse.go(&2, R.CypherEval<Maybe<&2, A.CypherExpr>>, done, item_kids(~hook, xs, db, u, p)), Nil{}) : R.CypherEval<Maybe<&2, A.CypherExpr>>}:
  match xs:
    case Nil{}:
      {==}
    case +x <> rest:
      list_walk(~hook, rest, whole, rewrite(~hook, Some{x}, db, u, p) <> done, db, u, p)

def call_walk(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +name: String, +distinct: Bool, xs: List<&2, A.CypherExpr>, +whole: Maybe<&2, A.CypherExpr>, +done: List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> {PX.subst_go(~hook, Some{A.expr_function{name, xs, distinct}}, 0n, Nil{}, whole, PX.subst_walk{done}, PX.subst_context{db, u, p}) == PX.subst_rebuilt(whole, List.reverse.go(&2, R.CypherEval<Maybe<&2, A.CypherExpr>>, done, item_kids(~hook, xs, db, u, p)), Nil{}) : R.CypherEval<Maybe<&2, A.CypherExpr>>}:
  match xs:
    case Nil{}:
      {==}
    case +x <> rest:
      call_walk(~hook, name, distinct, rest, whole, rewrite(~hook, Some{x}, db, u, p) <> done, db, u, p)

def map_walk(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, xs: List<&2, A.CypherMapEntryExpr>, +whole: Maybe<&2, A.CypherExpr>, +done: List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> {PX.subst_go(~hook, Some{A.expr_map{xs}}, 1n, Nil{}, whole, PX.subst_walk{done}, PX.subst_context{db, u, p}) == PX.subst_rebuilt(whole, List.reverse.go(&2, R.CypherEval<Maybe<&2, A.CypherExpr>>, done, entry_kids(~hook, xs, db, u, p)), Nil{}) : R.CypherEval<Maybe<&2, A.CypherExpr>>}:
  match xs:
    case Nil{}:
      {==}
    case A.cypher_map_entry_expr{key, +x} <> rest:
      map_walk(~hook, rest, whole, rewrite(~hook, Some{x}, db, u, p) <> done, db, u, p)

def case_walk(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +input: Maybe<&2, A.CypherExpr>, +fallback: Maybe<&2, A.CypherExpr>, xs: List<&2, A.CypherCaseBranch>, +whole: Maybe<&2, A.CypherExpr>, +done: List<&2, R.CypherEval<Maybe<&2, A.CypherExpr>>>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> {PX.subst_go(~hook, Some{A.expr_case{input, xs, fallback}}, 1n, Nil{}, whole, PX.subst_walk{done}, PX.subst_context{db, u, p}) == PX.subst_rebuilt(whole, rewrite(~hook, input, db, u, p) <> rewrite(~hook, fallback, db, u, p) <> List.reverse.go(&2, R.CypherEval<Maybe<&2, A.CypherExpr>>, done, branch_kids(~hook, xs, db, u, p)), Nil{}) : R.CypherEval<Maybe<&2, A.CypherExpr>>}:
  match xs:
    case Nil{}:
      {==}
    case A.cypher_case_branch{+copy, +when, +then} <> rest:
      case_walk(~hook, input, fallback, rest, whole, rewrite(~hook, Some{then}, db, u, p) <> rewrite(~hook, Some{when}, db, u, p) <> rewrite(~hook, copy, db, u, p) <> done, db, u, p)

def not_none1() -> {F.on1(None{}, F.v_not) == None{} : Maybe<&2, A.CypherValue>}:
  {==}

def not_val(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +arg: A.CypherExpr, r1: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s1: Maybe<&2, A.CypherValue>, h1: {val(r1, arg, db, u) == F.either(s1, val(r1, arg, db, u)) : Maybe<&2, A.CypherValue>}) -> {val(PX.subst_rebuilt(Some{A.expr_unary{A.unary_not{}, arg}}, [r1], Nil{}), A.expr_unary{A.unary_not{}, arg}, db, u) == F.either(F.on1(s1, F.v_not), val(PX.subst_rebuilt(Some{A.expr_unary{A.unary_not{}, arg}}, [r1], Nil{}), A.expr_unary{A.unary_not{}, arg}, db, u)) : Maybe<&2, A.CypherValue>}:
  match r1:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {val(PX.subst_rebuilt(Some{A.expr_unary{A.unary_not{}, arg}}, [R.eval_error{error}], Nil{}), A.expr_unary{A.unary_not{}, arg}, db, u) == F.either(F.on1(_, F.v_not), val(PX.subst_rebuilt(Some{A.expr_unary{A.unary_not{}, arg}}, [R.eval_error{error}], Nil{}), A.expr_unary{A.unary_not{}, arg}, db, u)) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.on1(None{}, F.v_not), None{}, not_none1()) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+c1}:
      mono_not(s1, F.sem(PX.replaced(c1, arg), db, u), h1)

def property_none1(+name: String) -> {F.on1(None{}, v => F.v_key(v, name)) == None{} : Maybe<&2, A.CypherValue>}:
  {==}

def property_val(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +name: String, +base: A.CypherExpr, r1: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s1: Maybe<&2, A.CypherValue>, h1: {val(r1, base, db, u) == F.either(s1, val(r1, base, db, u)) : Maybe<&2, A.CypherValue>}) -> {val(PX.subst_rebuilt(Some{A.expr_property{base, name}}, [r1], Nil{}), A.expr_property{base, name}, db, u) == F.either(F.on1(s1, v => F.v_key(v, name)), val(PX.subst_rebuilt(Some{A.expr_property{base, name}}, [r1], Nil{}), A.expr_property{base, name}, db, u)) : Maybe<&2, A.CypherValue>}:
  match r1:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {val(PX.subst_rebuilt(Some{A.expr_property{base, name}}, [R.eval_error{error}], Nil{}), A.expr_property{base, name}, db, u) == F.either(F.on1(_, v => F.v_key(v, name)), val(PX.subst_rebuilt(Some{A.expr_property{base, name}}, [R.eval_error{error}], Nil{}), A.expr_property{base, name}, db, u)) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.on1(None{}, v => F.v_key(v, name)), None{}, property_none1(name)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+c1}:
      mono_key(name, s1, F.sem(PX.replaced(c1, base), db, u), h1)

def index_none1(s2: Maybe<&2, A.CypherValue>) -> {F.on2(FI.v_index, None{}, s2) == None{} : Maybe<&2, A.CypherValue>}:
  match s2:
    case None{}:
      {==}
    case Some{v}:
      {==}

def index_none2(s1: Maybe<&2, A.CypherValue>) -> {F.on2(FI.v_index, s1, None{}) == None{} : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{v}:
      {==}

def index_val(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +base: A.CypherExpr, r1: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s1: Maybe<&2, A.CypherValue>, +index: A.CypherExpr, r2: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s2: Maybe<&2, A.CypherValue>, h1: {val(r1, base, db, u) == F.either(s1, val(r1, base, db, u)) : Maybe<&2, A.CypherValue>}, h2: {val(r2, index, db, u) == F.either(s2, val(r2, index, db, u)) : Maybe<&2, A.CypherValue>}) -> {val(PX.subst_rebuilt(Some{A.expr_index{base, index}}, [r1, r2], Nil{}), A.expr_index{base, index}, db, u) == F.either(F.on2(FI.v_index, s1, s2), val(PX.subst_rebuilt(Some{A.expr_index{base, index}}, [r1, r2], Nil{}), A.expr_index{base, index}, db, u)) : Maybe<&2, A.CypherValue>}:
  match r1:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {val(PX.subst_rebuilt(Some{A.expr_index{base, index}}, [R.eval_error{error}, r2], Nil{}), A.expr_index{base, index}, db, u) == F.either(F.on2(FI.v_index, _, s2), val(PX.subst_rebuilt(Some{A.expr_index{base, index}}, [R.eval_error{error}, r2], Nil{}), A.expr_index{base, index}, db, u)) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.on2(FI.v_index, None{}, s2), None{}, index_none1(s2)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+c1}:
      match r2:
        case R.eval_error{error}:
          %Equal.sym(Maybe<&2, A.CypherValue>, s2, None{}, none_of(s2, h2)) : {val(PX.subst_rebuilt(Some{A.expr_index{base, index}}, [R.eval_ok{c1}, R.eval_error{error}], Nil{}), A.expr_index{base, index}, db, u) == F.either(F.on2(FI.v_index, s1, _), val(PX.subst_rebuilt(Some{A.expr_index{base, index}}, [R.eval_ok{c1}, R.eval_error{error}], Nil{}), A.expr_index{base, index}, db, u)) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, F.on2(FI.v_index, s1, None{}), None{}, index_none2(s1)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
          {==}
        case R.eval_ok{+c2}:
          mono_index(s1, F.sem(PX.replaced(c1, base), db, u), s2, F.sem(PX.replaced(c2, index), db, u), h1, h2)

def binary_val(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +op: A.CypherBinaryOp, +left: A.CypherExpr, r1: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s1: Maybe<&2, A.CypherValue>, +right: A.CypherExpr, r2: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s2: Maybe<&2, A.CypherValue>, h1: {val(r1, left, db, u) == F.either(s1, val(r1, left, db, u)) : Maybe<&2, A.CypherValue>}, h2: {val(r2, right, db, u) == F.either(s2, val(r2, right, db, u)) : Maybe<&2, A.CypherValue>}) -> {val(PX.subst_rebuilt(Some{A.expr_binary{op, left, right}}, [r1, r2], Nil{}), A.expr_binary{op, left, right}, db, u) == F.either(F.binary_of(op, s1, s2), val(PX.subst_rebuilt(Some{A.expr_binary{op, left, right}}, [r1, r2], Nil{}), A.expr_binary{op, left, right}, db, u)) : Maybe<&2, A.CypherValue>}:
  match r1:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {val(PX.subst_rebuilt(Some{A.expr_binary{op, left, right}}, [R.eval_error{error}, r2], Nil{}), A.expr_binary{op, left, right}, db, u) == F.either(F.binary_of(op, _, s2), val(PX.subst_rebuilt(Some{A.expr_binary{op, left, right}}, [R.eval_error{error}, r2], Nil{}), A.expr_binary{op, left, right}, db, u)) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.binary_of(op, None{}, s2), None{}, binary_none1(op, s2)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+c1}:
      match r2:
        case R.eval_error{error}:
          %Equal.sym(Maybe<&2, A.CypherValue>, s2, None{}, none_of(s2, h2)) : {val(PX.subst_rebuilt(Some{A.expr_binary{op, left, right}}, [R.eval_ok{c1}, R.eval_error{error}], Nil{}), A.expr_binary{op, left, right}, db, u) == F.either(F.binary_of(op, s1, _), val(PX.subst_rebuilt(Some{A.expr_binary{op, left, right}}, [R.eval_ok{c1}, R.eval_error{error}], Nil{}), A.expr_binary{op, left, right}, db, u)) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, F.binary_of(op, s1, None{}), None{}, binary_none2(op, s1)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
          {==}
        case R.eval_ok{+c2}:
          mono_binary(op, s1, F.sem(PX.replaced(c1, left), db, u), s2, F.sem(PX.replaced(c2, right), db, u), h1, h2)

def slice_nn_none1() -> {F.sl(None{}, Some{None{}}, Some{None{}}) == None{} : Maybe<&2, A.CypherValue>}:
  {==}

def slice_nn_val(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +base: A.CypherExpr, r1: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s1: Maybe<&2, A.CypherValue>, h1: {val(r1, base, db, u) == F.either(s1, val(r1, base, db, u)) : Maybe<&2, A.CypherValue>}) -> {val(PX.subst_rebuilt(Some{A.expr_slice{base, None{}, None{}, None{}}}, [r1, R.eval_ok{None{}}, R.eval_ok{None{}}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, None{}, None{}, None{}}, db, u) == F.either(F.sl(s1, Some{None{}}, Some{None{}}), val(PX.subst_rebuilt(Some{A.expr_slice{base, None{}, None{}, None{}}}, [r1, R.eval_ok{None{}}, R.eval_ok{None{}}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, None{}, None{}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}:
  match r1:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {val(PX.subst_rebuilt(Some{A.expr_slice{base, None{}, None{}, None{}}}, [R.eval_error{error}, R.eval_ok{None{}}, R.eval_ok{None{}}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, None{}, None{}, None{}}, db, u) == F.either(F.sl(_, Some{None{}}, Some{None{}}), val(PX.subst_rebuilt(Some{A.expr_slice{base, None{}, None{}, None{}}}, [R.eval_error{error}, R.eval_ok{None{}}, R.eval_ok{None{}}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, None{}, None{}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.sl(None{}, Some{None{}}, Some{None{}}), None{}, slice_nn_none1()) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+c1}:
      mono_slice_nn(s1, F.sem(PX.replaced(c1, base), db, u), h1)

def slice_ns_none1(s2: Maybe<&2, A.CypherValue>) -> {F.sl(None{}, Some{None{}}, F.int_of(s2)) == None{} : Maybe<&2, A.CypherValue>}:
  match s2:
    case None{}:
      {==}
    case Some{v}:
      match v:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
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
        case A.cypher_list{+x0}:
          {==}
        case A.cypher_map{+x0}:
          {==}
        case A.cypher_node{+x0}:
          {==}
        case A.cypher_relationship{+x0}:
          {==}
        case A.cypher_path{+x0}:
          {==}

def slice_ns_none2(s1: Maybe<&2, A.CypherValue>) -> {F.sl(s1, Some{None{}}, F.int_of(None{})) == None{} : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{v}:
      {==}

def slice_ns_val(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +base: A.CypherExpr, r1: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s1: Maybe<&2, A.CypherValue>, +stop: A.CypherExpr, r2: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s2: Maybe<&2, A.CypherValue>, h1: {val(r1, base, db, u) == F.either(s1, val(r1, base, db, u)) : Maybe<&2, A.CypherValue>}, h2: {val(r2, stop, db, u) == F.either(s2, val(r2, stop, db, u)) : Maybe<&2, A.CypherValue>}) -> {val(PX.subst_rebuilt(Some{A.expr_slice{base, None{}, Some{stop}, None{}}}, [r1, R.eval_ok{None{}}, r2, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, None{}, Some{stop}, None{}}, db, u) == F.either(F.sl(s1, Some{None{}}, F.int_of(s2)), val(PX.subst_rebuilt(Some{A.expr_slice{base, None{}, Some{stop}, None{}}}, [r1, R.eval_ok{None{}}, r2, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, None{}, Some{stop}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}:
  match r1:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {val(PX.subst_rebuilt(Some{A.expr_slice{base, None{}, Some{stop}, None{}}}, [R.eval_error{error}, R.eval_ok{None{}}, r2, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, None{}, Some{stop}, None{}}, db, u) == F.either(F.sl(_, Some{None{}}, F.int_of(s2)), val(PX.subst_rebuilt(Some{A.expr_slice{base, None{}, Some{stop}, None{}}}, [R.eval_error{error}, R.eval_ok{None{}}, r2, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, None{}, Some{stop}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.sl(None{}, Some{None{}}, F.int_of(s2)), None{}, slice_ns_none1(s2)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+c1}:
      match r2:
        case R.eval_error{error}:
          %Equal.sym(Maybe<&2, A.CypherValue>, s2, None{}, none_of(s2, h2)) : {val(PX.subst_rebuilt(Some{A.expr_slice{base, None{}, Some{stop}, None{}}}, [R.eval_ok{c1}, R.eval_ok{None{}}, R.eval_error{error}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, None{}, Some{stop}, None{}}, db, u) == F.either(F.sl(s1, Some{None{}}, F.int_of(_)), val(PX.subst_rebuilt(Some{A.expr_slice{base, None{}, Some{stop}, None{}}}, [R.eval_ok{c1}, R.eval_ok{None{}}, R.eval_error{error}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, None{}, Some{stop}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, F.sl(s1, Some{None{}}, F.int_of(None{})), None{}, slice_ns_none2(s1)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
          {==}
        case R.eval_ok{+c2}:
          mono_slice_ns(s1, F.sem(PX.replaced(c1, base), db, u), s2, F.sem(PX.replaced(c2, stop), db, u), h1, h2)

def slice_sn_none1(s2: Maybe<&2, A.CypherValue>) -> {F.sl(None{}, F.int_of(s2), Some{None{}}) == None{} : Maybe<&2, A.CypherValue>}:
  match s2:
    case None{}:
      {==}
    case Some{v}:
      match v:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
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
        case A.cypher_list{+x0}:
          {==}
        case A.cypher_map{+x0}:
          {==}
        case A.cypher_node{+x0}:
          {==}
        case A.cypher_relationship{+x0}:
          {==}
        case A.cypher_path{+x0}:
          {==}

def slice_sn_none2(s1: Maybe<&2, A.CypherValue>) -> {F.sl(s1, F.int_of(None{}), Some{None{}}) == None{} : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{v}:
      {==}

def slice_sn_val(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +base: A.CypherExpr, r1: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s1: Maybe<&2, A.CypherValue>, +start: A.CypherExpr, r2: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s2: Maybe<&2, A.CypherValue>, h1: {val(r1, base, db, u) == F.either(s1, val(r1, base, db, u)) : Maybe<&2, A.CypherValue>}, h2: {val(r2, start, db, u) == F.either(s2, val(r2, start, db, u)) : Maybe<&2, A.CypherValue>}) -> {val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, None{}, None{}}}, [r1, r2, R.eval_ok{None{}}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, None{}, None{}}, db, u) == F.either(F.sl(s1, F.int_of(s2), Some{None{}}), val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, None{}, None{}}}, [r1, r2, R.eval_ok{None{}}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, None{}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}:
  match r1:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, None{}, None{}}}, [R.eval_error{error}, r2, R.eval_ok{None{}}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, None{}, None{}}, db, u) == F.either(F.sl(_, F.int_of(s2), Some{None{}}), val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, None{}, None{}}}, [R.eval_error{error}, r2, R.eval_ok{None{}}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, None{}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.sl(None{}, F.int_of(s2), Some{None{}}), None{}, slice_sn_none1(s2)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+c1}:
      match r2:
        case R.eval_error{error}:
          %Equal.sym(Maybe<&2, A.CypherValue>, s2, None{}, none_of(s2, h2)) : {val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, None{}, None{}}}, [R.eval_ok{c1}, R.eval_error{error}, R.eval_ok{None{}}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, None{}, None{}}, db, u) == F.either(F.sl(s1, F.int_of(_), Some{None{}}), val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, None{}, None{}}}, [R.eval_ok{c1}, R.eval_error{error}, R.eval_ok{None{}}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, None{}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, F.sl(s1, F.int_of(None{}), Some{None{}}), None{}, slice_sn_none2(s1)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
          {==}
        case R.eval_ok{+c2}:
          mono_slice_sn(s1, F.sem(PX.replaced(c1, base), db, u), s2, F.sem(PX.replaced(c2, start), db, u), h1, h2)

def slice_ss_none1(s2: Maybe<&2, A.CypherValue>, s3: Maybe<&2, A.CypherValue>) -> {F.sl(None{}, F.int_of(s2), F.int_of(s3)) == None{} : Maybe<&2, A.CypherValue>}:
  match s2:
    case None{}:
      match s3:
        case None{}:
          {==}
        case Some{v}:
          match v:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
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
            case A.cypher_list{+x0}:
              {==}
            case A.cypher_map{+x0}:
              {==}
            case A.cypher_node{+x0}:
              {==}
            case A.cypher_relationship{+x0}:
              {==}
            case A.cypher_path{+x0}:
              {==}
    case Some{v}:
      match v:
        case A.cypher_null{}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_bool{True{}}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_bool{False{}}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_integer{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_float{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_string{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_bytes{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_date{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_time{+x0, +x1}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_local_time{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_local_datetime{+x0, +x1}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_datetime{+x0, +x1, +x2, +x3}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_duration{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_point{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_list{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_map{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_node{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_relationship{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}
        case A.cypher_path{+x0}:
          match s3:
            case None{}:
              {==}
            case Some{v}:
              match v:
                case A.cypher_null{}:
                  {==}
                case A.cypher_bool{True{}}:
                  {==}
                case A.cypher_bool{False{}}:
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
                case A.cypher_list{+x0}:
                  {==}
                case A.cypher_map{+x0}:
                  {==}
                case A.cypher_node{+x0}:
                  {==}
                case A.cypher_relationship{+x0}:
                  {==}
                case A.cypher_path{+x0}:
                  {==}

def slice_ss_none2(s1: Maybe<&2, A.CypherValue>, s3: Maybe<&2, A.CypherValue>) -> {F.sl(s1, F.int_of(None{}), F.int_of(s3)) == None{} : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      match s3:
        case None{}:
          {==}
        case Some{v}:
          match v:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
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
            case A.cypher_list{+x0}:
              {==}
            case A.cypher_map{+x0}:
              {==}
            case A.cypher_node{+x0}:
              {==}
            case A.cypher_relationship{+x0}:
              {==}
            case A.cypher_path{+x0}:
              {==}
    case Some{v}:
      match s3:
        case None{}:
          {==}
        case Some{v}:
          match v:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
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
            case A.cypher_list{+x0}:
              {==}
            case A.cypher_map{+x0}:
              {==}
            case A.cypher_node{+x0}:
              {==}
            case A.cypher_relationship{+x0}:
              {==}
            case A.cypher_path{+x0}:
              {==}

def slice_ss_none3(s1: Maybe<&2, A.CypherValue>, s2: Maybe<&2, A.CypherValue>) -> {F.sl(s1, F.int_of(s2), F.int_of(None{})) == None{} : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      match s2:
        case None{}:
          {==}
        case Some{v}:
          match v:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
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
            case A.cypher_list{+x0}:
              {==}
            case A.cypher_map{+x0}:
              {==}
            case A.cypher_node{+x0}:
              {==}
            case A.cypher_relationship{+x0}:
              {==}
            case A.cypher_path{+x0}:
              {==}
    case Some{v}:
      match s2:
        case None{}:
          {==}
        case Some{v}:
          match v:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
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
            case A.cypher_list{+x0}:
              {==}
            case A.cypher_map{+x0}:
              {==}
            case A.cypher_node{+x0}:
              {==}
            case A.cypher_relationship{+x0}:
              {==}
            case A.cypher_path{+x0}:
              {==}

def slice_ss_val(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +base: A.CypherExpr, r1: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s1: Maybe<&2, A.CypherValue>, +start: A.CypherExpr, r2: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s2: Maybe<&2, A.CypherValue>, +stop: A.CypherExpr, r3: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s3: Maybe<&2, A.CypherValue>, h1: {val(r1, base, db, u) == F.either(s1, val(r1, base, db, u)) : Maybe<&2, A.CypherValue>}, h2: {val(r2, start, db, u) == F.either(s2, val(r2, start, db, u)) : Maybe<&2, A.CypherValue>}, h3: {val(r3, stop, db, u) == F.either(s3, val(r3, stop, db, u)) : Maybe<&2, A.CypherValue>}) -> {val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, Some{stop}, None{}}}, [r1, r2, r3, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, Some{stop}, None{}}, db, u) == F.either(F.sl(s1, F.int_of(s2), F.int_of(s3)), val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, Some{stop}, None{}}}, [r1, r2, r3, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, Some{stop}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}:
  match r1:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, Some{stop}, None{}}}, [R.eval_error{error}, r2, r3, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, Some{stop}, None{}}, db, u) == F.either(F.sl(_, F.int_of(s2), F.int_of(s3)), val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, Some{stop}, None{}}}, [R.eval_error{error}, r2, r3, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, Some{stop}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.sl(None{}, F.int_of(s2), F.int_of(s3)), None{}, slice_ss_none1(s2, s3)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+c1}:
      match r2:
        case R.eval_error{error}:
          %Equal.sym(Maybe<&2, A.CypherValue>, s2, None{}, none_of(s2, h2)) : {val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, Some{stop}, None{}}}, [R.eval_ok{c1}, R.eval_error{error}, r3, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, Some{stop}, None{}}, db, u) == F.either(F.sl(s1, F.int_of(_), F.int_of(s3)), val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, Some{stop}, None{}}}, [R.eval_ok{c1}, R.eval_error{error}, r3, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, Some{stop}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}
          %Equal.sym(Maybe<&2, A.CypherValue>, F.sl(s1, F.int_of(None{}), F.int_of(s3)), None{}, slice_ss_none2(s1, s3)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
          {==}
        case R.eval_ok{+c2}:
          match r3:
            case R.eval_error{error}:
              %Equal.sym(Maybe<&2, A.CypherValue>, s3, None{}, none_of(s3, h3)) : {val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, Some{stop}, None{}}}, [R.eval_ok{c1}, R.eval_ok{c2}, R.eval_error{error}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, Some{stop}, None{}}, db, u) == F.either(F.sl(s1, F.int_of(s2), F.int_of(_)), val(PX.subst_rebuilt(Some{A.expr_slice{base, Some{start}, Some{stop}, None{}}}, [R.eval_ok{c1}, R.eval_ok{c2}, R.eval_error{error}, R.eval_ok{None{}}], Nil{}), A.expr_slice{base, Some{start}, Some{stop}, None{}}, db, u)) : Maybe<&2, A.CypherValue>}
              %Equal.sym(Maybe<&2, A.CypherValue>, F.sl(s1, F.int_of(s2), F.int_of(None{})), None{}, slice_ss_none3(s1, s2)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
              {==}
            case R.eval_ok{+c3}:
              mono_slice_ss(s1, F.sem(PX.replaced(c1, base), db, u), s2, F.sem(PX.replaced(c2, start), db, u), s3, F.sem(PX.replaced(c3, stop), db, u), h1, h2, h3)

# --- the items of a list literal, a call, a map literal and a CASE -----------------------

def list_items(xs: List<&2, A.CypherExpr>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, db: R.CypherDatabase, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match m:
    case None{}:
      None{}
    case Some{us}:
      F.sem(A.expr_list{PX.items_replacing(xs, us)}, db, u)

def map_items(xs: List<&2, A.CypherMapEntryExpr>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, db: R.CypherDatabase, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match m:
    case None{}:
      None{}
    case Some{us}:
      F.sem(A.expr_map{PX.entries_replacing(xs, us)}, db, u)

# (r: what the ELSE becomes)
def case_items(xs: List<&2, A.CypherCaseBranch>, fallback: Maybe<&2, A.CypherExpr>, r: R.CypherEval<Maybe<&2, A.CypherExpr>>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, db: R.CypherDatabase, u: List<&2, R.CypherBinding>) -> Maybe<&2, A.CypherValue>:
  match r:
    case R.eval_error{error}:
      None{}
    case R.eval_ok{new}:
      match m:
        case None{}:
          None{}
        case Some{us}:
          F.sem(A.expr_case{None{}, PX.branches_replacing(xs, us), PX.replaced_maybe(new, fallback)}, db, u)

def list_step_none(s1: Maybe<&2, A.CypherValue>) -> {None{} == F.either(F.v_cons(s1, None{}), None{}) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{v}:
      {==}

def list_step(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +x: A.CypherExpr, +rest: List<&2, A.CypherExpr>, r: R.CypherEval<Maybe<&2, A.CypherExpr>>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, +s1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, h1: {val(r, x, db, u) == F.either(s1, val(r, x, db, u)) : Maybe<&2, A.CypherValue>}, h2: {list_items(rest, m, db, u) == F.either(s2, list_items(rest, m, db, u)) : Maybe<&2, A.CypherValue>}) -> {list_items(x <> rest, both(r, m), db, u) == F.either(F.v_cons(s1, s2), list_items(x <> rest, both(r, m), db, u)) : Maybe<&2, A.CypherValue>}:
  match r:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {list_items(x <> rest, both(R.eval_error{error}, m), db, u) == F.either(F.v_cons(_, s2), list_items(x <> rest, both(R.eval_error{error}, m), db, u)) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+c}:
      match m:
        case None{}:
          %Equal.sym(Maybe<&2, A.CypherValue>, s2, None{}, none_of(s2, h2)) : {list_items(x <> rest, both(R.eval_ok{c}, None{}), db, u) == F.either(F.v_cons(s1, _), list_items(x <> rest, both(R.eval_ok{c}, None{}), db, u)) : Maybe<&2, A.CypherValue>}
          list_step_none(s1)
        case Some{+us}:
          mono_cons(s1, F.sem(PX.replaced(c, x), db, u), s2, list_items(rest, Some{us}, db, u), h1, h2)

def map_step_none(+key: String, s1: Maybe<&2, A.CypherValue>) -> {None{} == F.either(F.v_put(key, s1, None{}), None{}) : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{v}:
      {==}

def map_step(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +key: String, +x: A.CypherExpr, +rest: List<&2, A.CypherMapEntryExpr>, r: R.CypherEval<Maybe<&2, A.CypherExpr>>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, +s1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, h1: {val(r, x, db, u) == F.either(s1, val(r, x, db, u)) : Maybe<&2, A.CypherValue>}, h2: {map_items(rest, m, db, u) == F.either(s2, map_items(rest, m, db, u)) : Maybe<&2, A.CypherValue>}) -> {map_items(A.cypher_map_entry_expr{key, x} <> rest, both(r, m), db, u) == F.either(F.v_put(key, s1, s2), map_items(A.cypher_map_entry_expr{key, x} <> rest, both(r, m), db, u)) : Maybe<&2, A.CypherValue>}:
  match r:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {map_items(A.cypher_map_entry_expr{key, x} <> rest, both(R.eval_error{error}, m), db, u) == F.either(F.v_put(key, _, s2), map_items(A.cypher_map_entry_expr{key, x} <> rest, both(R.eval_error{error}, m), db, u)) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+c}:
      match m:
        case None{}:
          %Equal.sym(Maybe<&2, A.CypherValue>, s2, None{}, none_of(s2, h2)) : {map_items(A.cypher_map_entry_expr{key, x} <> rest, both(R.eval_ok{c}, None{}), db, u) == F.either(F.v_put(key, s1, _), map_items(A.cypher_map_entry_expr{key, x} <> rest, both(R.eval_ok{c}, None{}), db, u)) : Maybe<&2, A.CypherValue>}
          map_step_none(key, s1)
        case Some{+us}:
          mono_put(key, s1, F.sem(PX.replaced(c, x), db, u), s2, map_items(rest, Some{us}, db, u), h1, h2)

def case_rest_none(s1: Maybe<&2, A.CypherValue>, s2: Maybe<&2, A.CypherValue>) -> {F.case_of(s1, s2, None{}) == None{} : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{v}:
      match v:
        case A.cypher_null{}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_bool{True{}}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_bool{False{}}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_integer{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_float{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_string{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_bytes{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_date{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_time{+x0, +x1}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_local_time{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_local_datetime{+x0, +x1}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_datetime{+x0, +x1, +x2, +x3}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_duration{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_point{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_list{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_map{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_node{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_relationship{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_path{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}

def case_then_none(s1: Maybe<&2, A.CypherValue>, s2: Maybe<&2, A.CypherValue>) -> {F.case_of(s1, None{}, s2) == None{} : Maybe<&2, A.CypherValue>}:
  match s1:
    case None{}:
      {==}
    case Some{v}:
      match v:
        case A.cypher_null{}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_bool{True{}}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_bool{False{}}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_integer{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_float{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_string{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_bytes{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_date{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_time{+x0, +x1}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_local_time{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_local_datetime{+x0, +x1}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_datetime{+x0, +x1, +x2, +x3}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_duration{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_point{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_list{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_map{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_node{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_relationship{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}
        case A.cypher_path{+x0}:
          match s2:
            case None{}:
              {==}
            case Some{w}:
              {==}

def case_step(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +when: A.CypherExpr, +then: A.CypherExpr, +rest: List<&2, A.CypherCaseBranch>, +fallback: Maybe<&2, A.CypherExpr>, rf: R.CypherEval<Maybe<&2, A.CypherExpr>>, rw: R.CypherEval<Maybe<&2, A.CypherExpr>>, rt: R.CypherEval<Maybe<&2, A.CypherExpr>>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, +s1: Maybe<&2, A.CypherValue>, +s2: Maybe<&2, A.CypherValue>, +s3: Maybe<&2, A.CypherValue>, h1: {val(rw, when, db, u) == F.either(s1, val(rw, when, db, u)) : Maybe<&2, A.CypherValue>}, h2: {val(rt, then, db, u) == F.either(s2, val(rt, then, db, u)) : Maybe<&2, A.CypherValue>}, h3: {case_items(rest, fallback, rf, m, db, u) == F.either(s3, case_items(rest, fallback, rf, m, db, u)) : Maybe<&2, A.CypherValue>}) -> {case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, rf, both(R.eval_ok{None{}}, both(rw, both(rt, m))), db, u) == F.either(F.case_of(s1, s2, s3), case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, rf, both(R.eval_ok{None{}}, both(rw, both(rt, m))), db, u)) : Maybe<&2, A.CypherValue>}:
  match rf:
    case R.eval_error{error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s3, None{}, none_of(s3, h3)) : {case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, R.eval_error{error}, both(R.eval_ok{None{}}, both(rw, both(rt, m))), db, u) == F.either(F.case_of(s1, s2, _), case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, R.eval_error{error}, both(R.eval_ok{None{}}, both(rw, both(rt, m))), db, u)) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.case_of(s1, s2, None{}), None{}, case_rest_none(s1, s2)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
      {==}
    case R.eval_ok{+cf}:
      match rw:
        case R.eval_error{error}:
          %Equal.sym(Maybe<&2, A.CypherValue>, s1, None{}, none_of(s1, h1)) : {case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, R.eval_ok{cf}, both(R.eval_ok{None{}}, both(R.eval_error{error}, both(rt, m))), db, u) == F.either(F.case_of(_, s2, s3), case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, R.eval_ok{cf}, both(R.eval_ok{None{}}, both(R.eval_error{error}, both(rt, m))), db, u)) : Maybe<&2, A.CypherValue>}
          {==}
        case R.eval_ok{+cw}:
          match rt:
            case R.eval_error{error}:
              %Equal.sym(Maybe<&2, A.CypherValue>, s2, None{}, none_of(s2, h2)) : {case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, R.eval_ok{cf}, both(R.eval_ok{None{}}, both(R.eval_ok{cw}, both(R.eval_error{error}, m))), db, u) == F.either(F.case_of(s1, _, s3), case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, R.eval_ok{cf}, both(R.eval_ok{None{}}, both(R.eval_ok{cw}, both(R.eval_error{error}, m))), db, u)) : Maybe<&2, A.CypherValue>}
              %Equal.sym(Maybe<&2, A.CypherValue>, F.case_of(s1, None{}, s3), None{}, case_then_none(s1, s3)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
              {==}
            case R.eval_ok{+ct}:
              match m:
                case None{}:
                  %Equal.sym(Maybe<&2, A.CypherValue>, s3, None{}, none_of(s3, h3)) : {case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, R.eval_ok{cf}, both(R.eval_ok{None{}}, both(R.eval_ok{cw}, both(R.eval_ok{ct}, None{}))), db, u) == F.either(F.case_of(s1, s2, _), case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, R.eval_ok{cf}, both(R.eval_ok{None{}}, both(R.eval_ok{cw}, both(R.eval_ok{ct}, None{}))), db, u)) : Maybe<&2, A.CypherValue>}
                  %Equal.sym(Maybe<&2, A.CypherValue>, F.case_of(s1, s2, None{}), None{}, case_rest_none(s1, s2)) : {None{} == F.either(_, None{}) : Maybe<&2, A.CypherValue>}
                  {==}
                case Some{+us}:
                  mono_case(s1, F.sem(PX.replaced(cw, when), db, u), s2, F.sem(PX.replaced(ct, then), db, u), s3, case_items(rest, fallback, R.eval_ok{cf}, Some{us}, db, u), h1, h2, h3)

def case_else(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +x: A.CypherExpr, r: R.CypherEval<Maybe<&2, A.CypherExpr>>, +s: Maybe<&2, A.CypherValue>, h: {val(r, x, db, u) == F.either(s, val(r, x, db, u)) : Maybe<&2, A.CypherValue>}) -> {case_items(Nil{}, Some{x}, r, Some{Nil{}}, db, u) == F.either(s, case_items(Nil{}, Some{x}, r, Some{Nil{}}, db, u)) : Maybe<&2, A.CypherValue>}:
  match r:
    case R.eval_error{error}:
      h
    case R.eval_ok{new}:
      match new:
        case None{}:
          h
        case Some{y}:
          h

def list_whole(+xs: List<&2, A.CypherExpr>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> {with_children(A.expr_list{xs}, Nil{}, m, db, u) == list_items(xs, m, db, u) : Maybe<&2, A.CypherValue>}:
  match m:
    case None{}:
      {==}
    case Some{us}:
      {==}

def map_whole(+xs: List<&2, A.CypherMapEntryExpr>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> {with_children(A.expr_map{xs}, Nil{}, m, db, u) == map_items(xs, m, db, u) : Maybe<&2, A.CypherValue>}:
  match m:
    case None{}:
      {==}
    case Some{us}:
      {==}

def list_closed(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +xs: List<&2, A.CypherExpr>) -> {val(rewrite(~hook, Some{A.expr_list{xs}}, db, u, p), A.expr_list{xs}, db, u) == list_items(xs, together(item_kids(~hook, xs, db, u, p)), db, u) : Maybe<&2, A.CypherValue>}:
  %Equal.sym(R.CypherEval<Maybe<&2, A.CypherExpr>>, rewrite(~hook, Some{A.expr_list{xs}}, db, u, p), PX.subst_rebuilt(Some{A.expr_list{xs}}, item_kids(~hook, xs, db, u, p), Nil{}), list_walk(~hook, xs, Some{A.expr_list{xs}}, Nil{}, db, u, p)) : {val(_, A.expr_list{xs}, db, u) == list_items(xs, together(item_kids(~hook, xs, db, u, p)), db, u) : Maybe<&2, A.CypherValue>}
  %Equal.sym(Maybe<&2, A.CypherValue>, val(PX.subst_rebuilt(Some{A.expr_list{xs}}, item_kids(~hook, xs, db, u, p), Nil{}), A.expr_list{xs}, db, u), with_children(A.expr_list{xs}, Nil{}, together(item_kids(~hook, xs, db, u, p)), db, u), rebuilt_val(A.expr_list{xs}, item_kids(~hook, xs, db, u, p), Nil{}, db, u)) : {_ == list_items(xs, together(item_kids(~hook, xs, db, u, p)), db, u) : Maybe<&2, A.CypherValue>}
  list_whole(xs, together(item_kids(~hook, xs, db, u, p)), db, u)

def map_closed(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +xs: List<&2, A.CypherMapEntryExpr>) -> {val(rewrite(~hook, Some{A.expr_map{xs}}, db, u, p), A.expr_map{xs}, db, u) == map_items(xs, together(entry_kids(~hook, xs, db, u, p)), db, u) : Maybe<&2, A.CypherValue>}:
  %Equal.sym(R.CypherEval<Maybe<&2, A.CypherExpr>>, rewrite(~hook, Some{A.expr_map{xs}}, db, u, p), PX.subst_rebuilt(Some{A.expr_map{xs}}, entry_kids(~hook, xs, db, u, p), Nil{}), map_walk(~hook, xs, Some{A.expr_map{xs}}, Nil{}, db, u, p)) : {val(_, A.expr_map{xs}, db, u) == map_items(xs, together(entry_kids(~hook, xs, db, u, p)), db, u) : Maybe<&2, A.CypherValue>}
  %Equal.sym(Maybe<&2, A.CypherValue>, val(PX.subst_rebuilt(Some{A.expr_map{xs}}, entry_kids(~hook, xs, db, u, p), Nil{}), A.expr_map{xs}, db, u), with_children(A.expr_map{xs}, Nil{}, together(entry_kids(~hook, xs, db, u, p)), db, u), rebuilt_val(A.expr_map{xs}, entry_kids(~hook, xs, db, u, p), Nil{}, db, u)) : {_ == map_items(xs, together(entry_kids(~hook, xs, db, u, p)), db, u) : Maybe<&2, A.CypherValue>}
  map_whole(xs, together(entry_kids(~hook, xs, db, u, p)), db, u)

def case_whole(+fallback: Maybe<&2, A.CypherExpr>, r: R.CypherEval<Maybe<&2, A.CypherExpr>>, +xs: List<&2, A.CypherCaseBranch>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>) -> {with_children(A.expr_case{None{}, xs, fallback}, Nil{}, both(R.eval_ok{None{}}, both(r, m)), db, u) == case_items(xs, fallback, r, m, db, u) : Maybe<&2, A.CypherValue>}:
  match r:
    case R.eval_error{error}:
      {==}
    case R.eval_ok{new}:
      match m:
        case None{}:
          {==}
        case Some{us}:
          {==}

def case_closed(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +fallback: Maybe<&2, A.CypherExpr>, +xs: List<&2, A.CypherCaseBranch>) -> {val(rewrite(~hook, Some{A.expr_case{None{}, xs, fallback}}, db, u, p), A.expr_case{None{}, xs, fallback}, db, u) == case_items(xs, fallback, rewrite(~hook, fallback, db, u, p), together(branch_kids(~hook, xs, db, u, p)), db, u) : Maybe<&2, A.CypherValue>}:
  %Equal.sym(R.CypherEval<Maybe<&2, A.CypherExpr>>, rewrite(~hook, Some{A.expr_case{None{}, xs, fallback}}, db, u, p), PX.subst_rebuilt(Some{A.expr_case{None{}, xs, fallback}}, R.eval_ok{None{}} <> rewrite(~hook, fallback, db, u, p) <> branch_kids(~hook, xs, db, u, p), Nil{}), case_walk(~hook, None{}, fallback, xs, Some{A.expr_case{None{}, xs, fallback}}, Nil{}, db, u, p)) : {val(_, A.expr_case{None{}, xs, fallback}, db, u) == case_items(xs, fallback, rewrite(~hook, fallback, db, u, p), together(branch_kids(~hook, xs, db, u, p)), db, u) : Maybe<&2, A.CypherValue>}
  %Equal.sym(Maybe<&2, A.CypherValue>, val(PX.subst_rebuilt(Some{A.expr_case{None{}, xs, fallback}}, R.eval_ok{None{}} <> rewrite(~hook, fallback, db, u, p) <> branch_kids(~hook, xs, db, u, p), Nil{}), A.expr_case{None{}, xs, fallback}, db, u), with_children(A.expr_case{None{}, xs, fallback}, Nil{}, together(R.eval_ok{None{}} <> rewrite(~hook, fallback, db, u, p) <> branch_kids(~hook, xs, db, u, p)), db, u), rebuilt_val(A.expr_case{None{}, xs, fallback}, R.eval_ok{None{}} <> rewrite(~hook, fallback, db, u, p) <> branch_kids(~hook, xs, db, u, p), Nil{}, db, u)) : {_ == case_items(xs, fallback, rewrite(~hook, fallback, db, u, p), together(branch_kids(~hook, xs, db, u, p)), db, u) : Maybe<&2, A.CypherValue>}
  case_whole(fallback, rewrite(~hook, fallback, db, u, p), xs, together(branch_kids(~hook, xs, db, u, p)), db, u)

def call_whole(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +name: String, +distinct: Bool, +xs: List<&2, A.CypherExpr>, m: Maybe<&2, List<&2, Maybe<&2, A.CypherExpr>>>, +s: Maybe<&2, A.CypherValue>, h: {list_items(xs, m, db, u) == F.either(s, list_items(xs, m, db, u)) : Maybe<&2, A.CypherValue>}) -> {with_children(A.expr_function{name, xs, distinct}, Nil{}, m, db, u) == F.either(F.fn_of(name, distinct, db, s), with_children(A.expr_function{name, xs, distinct}, Nil{}, m, db, u)) : Maybe<&2, A.CypherValue>}:
  match m:
    case None{}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s, None{}, none_of(s, h)) : {None{} == F.either(F.fn_of(name, distinct, db, _), None{}) : Maybe<&2, A.CypherValue>}
      {==}
    case Some{+us}:
      %Equal.sym(Maybe<&2, A.CypherValue>, F.sem(A.expr_function{name, PX.items_replacing(xs, us), distinct}, db, u), F.fn_of(name, distinct, db, F.sem_go(A.expr_function{name, PX.items_replacing(xs, us), distinct}, True{}, db, u, None{})), call_value(name, distinct, PX.items_replacing(xs, us), db, u, None{})) : {_ == F.either(F.fn_of(name, distinct, db, s), _) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.sem_go(A.expr_function{name, PX.items_replacing(xs, us), distinct}, True{}, db, u, None{}), F.sem(A.expr_list{PX.items_replacing(xs, us)}, db, u), args_list(name, distinct, PX.items_replacing(xs, us), db, u)) : {F.fn_of(name, distinct, db, _) == F.either(F.fn_of(name, distinct, db, s), F.fn_of(name, distinct, db, _)) : Maybe<&2, A.CypherValue>}
      mono_call(name, distinct, db, s, F.sem(A.expr_list{PX.items_replacing(xs, us)}, db, u), h)

def call_args(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +name: String, +distinct: Bool, +xs: List<&2, A.CypherExpr>, +s: Maybe<&2, A.CypherValue>, h: {list_items(xs, together(item_kids(~hook, xs, db, u, p)), db, u) == F.either(s, list_items(xs, together(item_kids(~hook, xs, db, u, p)), db, u)) : Maybe<&2, A.CypherValue>}) -> {val(PX.subst_go(~hook, Some{A.expr_function{name, xs, distinct}}, 0n, Nil{}, Some{A.expr_function{name, xs, distinct}}, PX.subst_walk{Nil{}}, PX.subst_context{db, u, p}), A.expr_function{name, xs, distinct}, db, u) == F.either(F.fn_of(name, distinct, db, s), val(PX.subst_go(~hook, Some{A.expr_function{name, xs, distinct}}, 0n, Nil{}, Some{A.expr_function{name, xs, distinct}}, PX.subst_walk{Nil{}}, PX.subst_context{db, u, p}), A.expr_function{name, xs, distinct}, db, u)) : Maybe<&2, A.CypherValue>}:
  %Equal.sym(R.CypherEval<Maybe<&2, A.CypherExpr>>, PX.subst_go(~hook, Some{A.expr_function{name, xs, distinct}}, 0n, Nil{}, Some{A.expr_function{name, xs, distinct}}, PX.subst_walk{Nil{}}, PX.subst_context{db, u, p}), PX.subst_rebuilt(Some{A.expr_function{name, xs, distinct}}, item_kids(~hook, xs, db, u, p), Nil{}), call_walk(~hook, name, distinct, xs, Some{A.expr_function{name, xs, distinct}}, Nil{}, db, u, p)) : {val(_, A.expr_function{name, xs, distinct}, db, u) == F.either(F.fn_of(name, distinct, db, s), val(_, A.expr_function{name, xs, distinct}, db, u)) : Maybe<&2, A.CypherValue>}
  %Equal.sym(Maybe<&2, A.CypherValue>, val(PX.subst_rebuilt(Some{A.expr_function{name, xs, distinct}}, item_kids(~hook, xs, db, u, p), Nil{}), A.expr_function{name, xs, distinct}, db, u), with_children(A.expr_function{name, xs, distinct}, Nil{}, together(item_kids(~hook, xs, db, u, p)), db, u), rebuilt_val(A.expr_function{name, xs, distinct}, item_kids(~hook, xs, db, u, p), Nil{}, db, u)) : {_ == F.either(F.fn_of(name, distinct, db, s), _) : Maybe<&2, A.CypherValue>}
  call_whole(db, u, name, distinct, xs, together(item_kids(~hook, xs, db, u, p)), s, h)

# a pattern as an argument has no value, so the arguments have none

def NoneIfPattern(x: A.CypherExpr, +s: Maybe<&2, A.CypherValue>) -> Type:
  match x:
    case A.expr_literal{value}:
      {0n == 0n : Nat}
    case A.expr_variable{name}:
      {0n == 0n : Nat}
    case A.expr_parameter{name}:
      {0n == 0n : Nat}
    case A.expr_property{base, name}:
      {0n == 0n : Nat}
    case A.expr_label_test{base, label}:
      {0n == 0n : Nat}
    case A.expr_index{base, index}:
      {0n == 0n : Nat}
    case A.expr_slice{base, start, stop, step}:
      {0n == 0n : Nat}
    case A.expr_unary{op, arg}:
      {0n == 0n : Nat}
    case A.expr_binary{op, left, right}:
      {0n == 0n : Nat}
    case A.expr_function{name, xs, distinct}:
      {0n == 0n : Nat}
    case A.expr_case{input, branches, fallback}:
      {0n == 0n : Nat}
    case A.expr_list{xs}:
      {0n == 0n : Nat}
    case A.expr_map{xs}:
      {0n == 0n : Nat}
    case A.expr_list_comprehension{variable, list, where_expr, projection}:
      {0n == 0n : Nat}
    case A.expr_pattern{pattern}:
      {s == None{} : Maybe<&2, A.CypherValue>}
    case A.expr_count_star{}:
      {0n == 0n : Nat}
    case A.expr_star{}:
      {0n == 0n : Nat}
    case A.expr_all{}:
      {0n == 0n : Nat}
    case A.expr_quantifier{kind, variable, list, where_expr}:
      {0n == 0n : Nat}
    case A.expr_exists{pattern}:
      {0n == 0n : Nat}
    case A.expr_exists_subquery{tokens}:
      {0n == 0n : Nat}
    case A.expr_count_subquery{tokens}:
      {0n == 0n : Nat}
    case A.expr_pattern_comprehension{variable, pattern, where_expr, projection}:
      {0n == 0n : Nat}
    case A.expr_reduce{accumulator, init, variable, list, expression}:
      {0n == 0n : Nat}

def pattern_argument(x: A.CypherExpr, -s: Maybe<&2, A.CypherValue>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> NoneIfPattern(x, F.v_cons(F.sem_go(x, False{}, db, u, Some{p}), s)):
  match x:
    case A.expr_literal{+value}:
      {==}
    case A.expr_variable{+name}:
      {==}
    case A.expr_parameter{+name}:
      {==}
    case A.expr_property{+base, +name}:
      {==}
    case A.expr_label_test{+base, +label}:
      {==}
    case A.expr_index{+base, +index}:
      {==}
    case A.expr_slice{+base, +start, +stop, +step}:
      {==}
    case A.expr_unary{+op, +arg}:
      {==}
    case A.expr_binary{+op, +left, +right}:
      {==}
    case A.expr_function{+name, +xs, +distinct}:
      {==}
    case A.expr_case{+input, +branches, +fallback}:
      {==}
    case A.expr_list{+xs}:
      {==}
    case A.expr_map{+xs}:
      {==}
    case A.expr_list_comprehension{+variable, +list, +where_expr, +projection}:
      {==}
    case A.expr_pattern{+pattern}:
      {==}
    case A.expr_count_star{}:
      {==}
    case A.expr_star{}:
      {==}
    case A.expr_all{}:
      {==}
    case A.expr_quantifier{+kind, +variable, +list, +where_expr}:
      {==}
    case A.expr_exists{+pattern}:
      {==}
    case A.expr_exists_subquery{+tokens}:
      {==}
    case A.expr_count_subquery{+tokens}:
      {==}
    case A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}:
      {==}
    case A.expr_reduce{+accumulator, +init, +variable, +list, +expression}:
      {==}

def call_items(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +name: String, +distinct: Bool, +x: A.CypherExpr, +rest: List<&2, A.CypherExpr>, +s: Maybe<&2, A.CypherValue>, hx: NoneIfPattern(x, s), h: {list_items(x <> rest, together(item_kids(~hook, x <> rest, db, u, p)), db, u) == F.either(s, list_items(x <> rest, together(item_kids(~hook, x <> rest, db, u, p)), db, u)) : Maybe<&2, A.CypherValue>}) -> {val(rewrite(~hook, Some{A.expr_function{name, x <> rest, distinct}}, db, u, p), A.expr_function{name, x <> rest, distinct}, db, u) == F.either(F.fn_of(name, distinct, db, s), val(rewrite(~hook, Some{A.expr_function{name, x <> rest, distinct}}, db, u, p), A.expr_function{name, x <> rest, distinct}, db, u)) : Maybe<&2, A.CypherValue>}:
  match x:
    case A.expr_literal{+x_value}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_literal{x_value} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_literal{x_value} <> y <> more, s, h)
    case A.expr_variable{+x_name}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_variable{x_name} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_variable{x_name} <> y <> more, s, h)
    case A.expr_parameter{+x_name}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_parameter{x_name} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_parameter{x_name} <> y <> more, s, h)
    case A.expr_property{+x_base, +x_name}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_property{x_base, x_name} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_property{x_base, x_name} <> y <> more, s, h)
    case A.expr_label_test{+x_base, +x_label}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_label_test{x_base, x_label} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_label_test{x_base, x_label} <> y <> more, s, h)
    case A.expr_index{+x_base, +x_index}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_index{x_base, x_index} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_index{x_base, x_index} <> y <> more, s, h)
    case A.expr_slice{+x_base, +x_start, +x_stop, +x_step}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_slice{x_base, x_start, x_stop, x_step} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_slice{x_base, x_start, x_stop, x_step} <> y <> more, s, h)
    case A.expr_unary{+x_op, +x_arg}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_unary{x_op, x_arg} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_unary{x_op, x_arg} <> y <> more, s, h)
    case A.expr_binary{+x_op, +x_left, +x_right}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_binary{x_op, x_left, x_right} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_binary{x_op, x_left, x_right} <> y <> more, s, h)
    case A.expr_function{+x_name, +x_xs, +x_distinct}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_function{x_name, x_xs, x_distinct} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_function{x_name, x_xs, x_distinct} <> y <> more, s, h)
    case A.expr_case{+x_input, +x_branches, +x_fallback}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_case{x_input, x_branches, x_fallback} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_case{x_input, x_branches, x_fallback} <> y <> more, s, h)
    case A.expr_list{+x_xs}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_list{x_xs} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_list{x_xs} <> y <> more, s, h)
    case A.expr_map{+x_xs}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_map{x_xs} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_map{x_xs} <> y <> more, s, h)
    case A.expr_list_comprehension{+x_variable, +x_list, +x_where_expr, +x_projection}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_list_comprehension{x_variable, x_list, x_where_expr, x_projection} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_list_comprehension{x_variable, x_list, x_where_expr, x_projection} <> y <> more, s, h)
    case A.expr_pattern{+x_pattern}:
      match rest:
        case Nil{}:
          %Equal.sym(Maybe<&2, A.CypherValue>, s, None{}, hx) : {val(rewrite(~hook, Some{A.expr_function{name, A.expr_pattern{x_pattern} <> Nil{}, distinct}}, db, u, p), A.expr_function{name, A.expr_pattern{x_pattern} <> Nil{}, distinct}, db, u) == F.either(F.fn_of(name, distinct, db, _), val(rewrite(~hook, Some{A.expr_function{name, A.expr_pattern{x_pattern} <> Nil{}, distinct}}, db, u, p), A.expr_function{name, A.expr_pattern{x_pattern} <> Nil{}, distinct}, db, u)) : Maybe<&2, A.CypherValue>}
          {==}
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_pattern{x_pattern} <> y <> more, s, h)
    case A.expr_count_star{}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_count_star{} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_count_star{} <> y <> more, s, h)
    case A.expr_star{}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_star{} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_star{} <> y <> more, s, h)
    case A.expr_all{}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_all{} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_all{} <> y <> more, s, h)
    case A.expr_quantifier{+x_kind, +x_variable, +x_list, +x_where_expr}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_quantifier{x_kind, x_variable, x_list, x_where_expr} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_quantifier{x_kind, x_variable, x_list, x_where_expr} <> y <> more, s, h)
    case A.expr_exists{+x_pattern}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_exists{x_pattern} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_exists{x_pattern} <> y <> more, s, h)
    case A.expr_exists_subquery{+x_tokens}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_exists_subquery{x_tokens} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_exists_subquery{x_tokens} <> y <> more, s, h)
    case A.expr_count_subquery{+x_tokens}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_count_subquery{x_tokens} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_count_subquery{x_tokens} <> y <> more, s, h)
    case A.expr_pattern_comprehension{+x_variable, +x_pattern, +x_where_expr, +x_projection}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_pattern_comprehension{x_variable, x_pattern, x_where_expr, x_projection} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_pattern_comprehension{x_variable, x_pattern, x_where_expr, x_projection} <> y <> more, s, h)
    case A.expr_reduce{+x_accumulator, +x_init, +x_variable, +x_list, +x_expression}:
      match rest:
        case Nil{}:
          call_args(~hook, db, u, p, name, distinct, A.expr_reduce{x_accumulator, x_init, x_variable, x_list, x_expression} <> Nil{}, s, h)
        case +y <> +more:
          call_args(~hook, db, u, p, name, distinct, A.expr_reduce{x_accumulator, x_init, x_variable, x_list, x_expression} <> y <> more, s, h)

# --- V(e) is kept by the rewriting ------------------------------------------------------

def rewritten_truth(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, h: {val(rewrite(~hook, Some{e}, db, u, p), e, db, u) == F.either(F.sem_go(e, False{}, db, u, Some{p}), val(rewrite(~hook, Some{e}, db, u, p), e, db, u)) : Maybe<&2, A.CypherValue>}) -> {val(rewrite(~hook, Some{e}, db, u, p), e, db, u) == F.either(F.truth_of(Some{p}, e, F.sem_go(e, False{}, db, u, Some{p}), db, u), val(rewrite(~hook, Some{e}, db, u, p), e, db, u)) : Maybe<&2, A.CypherValue>}:
  match e:
    case A.expr_literal{+value}:
      h
    case A.expr_variable{+name}:
      h
    case A.expr_parameter{+name}:
      h
    case A.expr_property{+base, +name}:
      h
    case A.expr_label_test{+base, +label}:
      h
    case A.expr_index{+base, +index}:
      h
    case A.expr_slice{+base, +start, +stop, +step}:
      h
    case A.expr_unary{+op, +arg}:
      h
    case A.expr_binary{+op, +left, +right}:
      h
    case A.expr_function{+name, +xs, +distinct}:
      h
    case A.expr_case{+input, +branches, +fallback}:
      h
    case A.expr_list{+xs}:
      h
    case A.expr_map{+xs}:
      h
    case A.expr_list_comprehension{+variable, +list, +where_expr, +projection}:
      h
    case A.expr_pattern{+pattern}:
      pattern_val(PE.match_pattern(pattern, db, u, p), A.expr_pattern{pattern}, db, u)
    case A.expr_count_star{}:
      h
    case A.expr_star{}:
      h
    case A.expr_all{}:
      h
    case A.expr_quantifier{+kind, +variable, +list, +where_expr}:
      h
    case A.expr_exists{+pattern}:
      h
    case A.expr_exists_subquery{+tokens}:
      h
    case A.expr_count_subquery{+tokens}:
      h
    case A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}:
      h
    case A.expr_reduce{+accumulator, +init, +variable, +list, +expression}:
      h

def rewritten_operand(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, logic: Bool, +e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, h: {val(rewrite(~hook, Some{e}, db, u, p), e, db, u) == F.either(F.sem_go(e, False{}, db, u, Some{p}), val(rewrite(~hook, Some{e}, db, u, p), e, db, u)) : Maybe<&2, A.CypherValue>}) -> {val(rewrite(~hook, Some{e}, db, u, p), e, db, u) == F.either(F.operand_of(Some{p}, logic, e, F.sem_go(e, False{}, db, u, Some{p}), db, u), val(rewrite(~hook, Some{e}, db, u, p), e, db, u)) : Maybe<&2, A.CypherValue>}:
  match logic:
    case True{}:
      rewritten_truth(~hook, e, db, u, p, h)
    case False{}:
      h

# what is proved of e: its own claim, or, for a list literal, a call, a map
# literal or a CASE holding the items left, that of those items

def Rewritten(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, items: Bool, +e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> Type:
  match items:
    case False{}:
      {val(rewrite(~hook, Some{e}, db, u, p), e, db, u) == F.either(F.sem_go(e, False{}, db, u, Some{p}), val(rewrite(~hook, Some{e}, db, u, p), e, db, u)) : Maybe<&2, A.CypherValue>}
    case True{}:
      match e:
        case A.expr_literal{+value}:
          {0n == 0n : Nat}
        case A.expr_variable{+name}:
          {0n == 0n : Nat}
        case A.expr_parameter{+name}:
          {0n == 0n : Nat}
        case A.expr_property{+base, +name}:
          {0n == 0n : Nat}
        case A.expr_label_test{+base, +label}:
          {0n == 0n : Nat}
        case A.expr_index{+base, +index}:
          {0n == 0n : Nat}
        case A.expr_slice{+base, +start, +stop, +step}:
          {0n == 0n : Nat}
        case A.expr_unary{+op, +arg}:
          {0n == 0n : Nat}
        case A.expr_binary{+op, +left, +right}:
          {0n == 0n : Nat}
        case A.expr_function{+name, +xs, +distinct}:
          {list_items(xs, together(item_kids(~hook, xs, db, u, p)), db, u) == F.either(F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, Some{p}), list_items(xs, together(item_kids(~hook, xs, db, u, p)), db, u)) : Maybe<&2, A.CypherValue>}
        case A.expr_case{+input, +branches, +fallback}:
          match input:
            case None{}:
              {case_items(branches, fallback, rewrite(~hook, fallback, db, u, p), together(branch_kids(~hook, branches, db, u, p)), db, u) == F.either(F.sem_go(A.expr_case{None{}, branches, fallback}, False{}, db, u, Some{p}), case_items(branches, fallback, rewrite(~hook, fallback, db, u, p), together(branch_kids(~hook, branches, db, u, p)), db, u)) : Maybe<&2, A.CypherValue>}
            case Some{x}:
              {0n == 0n : Nat}
        case A.expr_list{+xs}:
          {list_items(xs, together(item_kids(~hook, xs, db, u, p)), db, u) == F.either(F.sem_go(A.expr_list{xs}, False{}, db, u, Some{p}), list_items(xs, together(item_kids(~hook, xs, db, u, p)), db, u)) : Maybe<&2, A.CypherValue>}
        case A.expr_map{+xs}:
          {map_items(xs, together(entry_kids(~hook, xs, db, u, p)), db, u) == F.either(F.sem_go(A.expr_map{xs}, False{}, db, u, Some{p}), map_items(xs, together(entry_kids(~hook, xs, db, u, p)), db, u)) : Maybe<&2, A.CypherValue>}
        case A.expr_list_comprehension{+variable, +list, +where_expr, +projection}:
          {0n == 0n : Nat}
        case A.expr_pattern{+pattern}:
          {0n == 0n : Nat}
        case A.expr_count_star{}:
          {0n == 0n : Nat}
        case A.expr_star{}:
          {0n == 0n : Nat}
        case A.expr_all{}:
          {0n == 0n : Nat}
        case A.expr_quantifier{+kind, +variable, +list, +where_expr}:
          {0n == 0n : Nat}
        case A.expr_exists{+pattern}:
          {0n == 0n : Nat}
        case A.expr_exists_subquery{+tokens}:
          {0n == 0n : Nat}
        case A.expr_count_subquery{+tokens}:
          {0n == 0n : Nat}
        case A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}:
          {0n == 0n : Nat}
        case A.expr_reduce{+accumulator, +init, +variable, +list, +expression}:
          {0n == 0n : Nat}

def rewritten(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, e: A.CypherExpr, items: Bool, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> Rewritten(~hook, items, e, db, u, p):
  match e:
    case A.expr_literal{+value}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_variable{+name}:
      match items:
        case False{}:
          same(F.record_get(name, u))
        case True{}:
          {==}
    case A.expr_parameter{+name}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_property{+base, +name}:
      match items:
        case False{}:
          property_val(db, u, name, base, rewrite(~hook, Some{base}, db, u, p), F.sem_go(base, False{}, db, u, Some{p}), rewritten(~hook, base, False{}, db, u, p))
        case True{}:
          {==}
    case A.expr_label_test{+base, +label}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_index{+base, +index}:
      match items:
        case False{}:
          index_val(db, u, base, rewrite(~hook, Some{base}, db, u, p), F.sem_go(base, False{}, db, u, Some{p}), index, rewrite(~hook, Some{index}, db, u, p), F.sem_go(index, False{}, db, u, Some{p}), rewritten(~hook, base, False{}, db, u, p), rewritten(~hook, index, False{}, db, u, p))
        case True{}:
          {==}
    case A.expr_slice{+base, +start, +stop, +step}:
      match start:
        case None{}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      slice_nn_val(db, u, base, rewrite(~hook, Some{base}, db, u, p), F.sem_go(base, False{}, db, u, Some{p}), rewritten(~hook, base, False{}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
            case Some{+t}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      slice_ns_val(db, u, base, rewrite(~hook, Some{base}, db, u, p), F.sem_go(base, False{}, db, u, Some{p}), t, rewrite(~hook, Some{t}, db, u, p), F.sem_go(t, False{}, db, u, Some{p}), rewritten(~hook, base, False{}, db, u, p), rewritten(~hook, t, False{}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
        case Some{+s}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      slice_sn_val(db, u, base, rewrite(~hook, Some{base}, db, u, p), F.sem_go(base, False{}, db, u, Some{p}), s, rewrite(~hook, Some{s}, db, u, p), F.sem_go(s, False{}, db, u, Some{p}), rewritten(~hook, base, False{}, db, u, p), rewritten(~hook, s, False{}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
            case Some{+t}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      slice_ss_val(db, u, base, rewrite(~hook, Some{base}, db, u, p), F.sem_go(base, False{}, db, u, Some{p}), s, rewrite(~hook, Some{s}, db, u, p), F.sem_go(s, False{}, db, u, Some{p}), t, rewrite(~hook, Some{t}, db, u, p), F.sem_go(t, False{}, db, u, Some{p}), rewritten(~hook, base, False{}, db, u, p), rewritten(~hook, s, False{}, db, u, p), rewritten(~hook, t, False{}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
    case A.expr_unary{+op, +arg}:
      match op:
        case A.unary_not{}:
          match items:
            case False{}:
              not_val(db, u, arg, rewrite(~hook, Some{arg}, db, u, p), F.truth_of(Some{p}, arg, F.sem_go(arg, False{}, db, u, Some{p}), db, u), rewritten_truth(~hook, arg, db, u, p, rewritten(~hook, arg, False{}, db, u, p)))
            case True{}:
              {==}
        case A.unary_plus{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.unary_minus{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
    case A.expr_binary{+op, +left, +right}:
      match items:
        case False{}:
          binary_val(db, u, op, left, rewrite(~hook, Some{left}, db, u, p), F.operand_of(Some{p}, F.is_logic(op), left, F.sem_go(left, False{}, db, u, Some{p}), db, u), right, rewrite(~hook, Some{right}, db, u, p), F.operand_of(Some{p}, F.is_logic(op), right, F.sem_go(right, False{}, db, u, Some{p}), db, u), rewritten_operand(~hook, F.is_logic(op), left, db, u, p, rewritten(~hook, left, False{}, db, u, p)), rewritten_operand(~hook, F.is_logic(op), right, db, u, p, rewritten(~hook, right, False{}, db, u, p)))
        case True{}:
          {==}
    case A.expr_function{+name, +xs, +distinct}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              call_args(~hook, db, u, p, name, distinct, Nil{}, Some{A.cypher_list{Nil{}}}, {==})
            case True{}:
              {==}
        case +x <> +rest:
          match items:
            case False{}:
              call_items(~hook, db, u, p, name, distinct, x, rest, F.v_cons(F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, Some{p})), pattern_argument(x, F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, Some{p}), db, u, p), list_step(db, u, x, rest, rewrite(~hook, Some{x}, db, u, p), together(item_kids(~hook, rest, db, u, p)), F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, Some{p}), rewritten(~hook, x, False{}, db, u, p), rewritten(~hook, A.expr_function{name, rest, distinct}, True{}, db, u, p)))
            case True{}:
              list_step(db, u, x, rest, rewrite(~hook, Some{x}, db, u, p), together(item_kids(~hook, rest, db, u, p)), F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, Some{p}), rewritten(~hook, x, False{}, db, u, p), rewritten(~hook, A.expr_function{name, rest, distinct}, True{}, db, u, p))
    case A.expr_case{+input, +branches, +fallback}:
      match input:
        case Some{x}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case None{}:
          match branches:
            case Nil{}:
              match fallback:
                case None{}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
                case Some{+f}:
                  match items:
                    case False{}:
                      %Equal.sym(Maybe<&2, A.CypherValue>, val(rewrite(~hook, Some{A.expr_case{None{}, Nil{}, Some{f}}}, db, u, p), A.expr_case{None{}, Nil{}, Some{f}}, db, u), case_items(Nil{}, Some{f}, rewrite(~hook, Some{f}, db, u, p), together(branch_kids(~hook, Nil{}, db, u, p)), db, u), case_closed(~hook, db, u, p, Some{f}, Nil{})) : {_ == F.either(F.sem_go(f, False{}, db, u, Some{p}), _) : Maybe<&2, A.CypherValue>}
                      case_else(db, u, f, rewrite(~hook, Some{f}, db, u, p), F.sem_go(f, False{}, db, u, Some{p}), rewritten(~hook, f, False{}, db, u, p))
                    case True{}:
                      case_else(db, u, f, rewrite(~hook, Some{f}, db, u, p), F.sem_go(f, False{}, db, u, Some{p}), rewritten(~hook, f, False{}, db, u, p))
            case A.cypher_case_branch{copy, +when, +then} <> +rest:
              match copy:
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
                case None{}:
                  match items:
                    case False{}:
                      %Equal.sym(Maybe<&2, A.CypherValue>, val(rewrite(~hook, Some{A.expr_case{None{}, A.cypher_case_branch{None{}, when, then} <> rest, fallback}}, db, u, p), A.expr_case{None{}, A.cypher_case_branch{None{}, when, then} <> rest, fallback}, db, u), case_items(A.cypher_case_branch{None{}, when, then} <> rest, fallback, rewrite(~hook, fallback, db, u, p), together(branch_kids(~hook, A.cypher_case_branch{None{}, when, then} <> rest, db, u, p)), db, u), case_closed(~hook, db, u, p, fallback, A.cypher_case_branch{None{}, when, then} <> rest)) : {_ == F.either(F.sem_go(A.expr_case{None{}, A.cypher_case_branch{None{}, when, then} <> rest, fallback}, False{}, db, u, Some{p}), _) : Maybe<&2, A.CypherValue>}
                      case_step(db, u, when, then, rest, fallback, rewrite(~hook, fallback, db, u, p), rewrite(~hook, Some{when}, db, u, p), rewrite(~hook, Some{then}, db, u, p), together(branch_kids(~hook, rest, db, u, p)), F.truth_of(Some{p}, when, F.sem_go(when, False{}, db, u, Some{p}), db, u), F.sem_go(then, False{}, db, u, Some{p}), F.sem_go(A.expr_case{None{}, rest, fallback}, False{}, db, u, Some{p}), rewritten_truth(~hook, when, db, u, p, rewritten(~hook, when, False{}, db, u, p)), rewritten(~hook, then, False{}, db, u, p), rewritten(~hook, A.expr_case{None{}, rest, fallback}, True{}, db, u, p))
                    case True{}:
                      case_step(db, u, when, then, rest, fallback, rewrite(~hook, fallback, db, u, p), rewrite(~hook, Some{when}, db, u, p), rewrite(~hook, Some{then}, db, u, p), together(branch_kids(~hook, rest, db, u, p)), F.truth_of(Some{p}, when, F.sem_go(when, False{}, db, u, Some{p}), db, u), F.sem_go(then, False{}, db, u, Some{p}), F.sem_go(A.expr_case{None{}, rest, fallback}, False{}, db, u, Some{p}), rewritten_truth(~hook, when, db, u, p, rewritten(~hook, when, False{}, db, u, p)), rewritten(~hook, then, False{}, db, u, p), rewritten(~hook, A.expr_case{None{}, rest, fallback}, True{}, db, u, p))
    case A.expr_list{+xs}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case +x <> +rest:
          match items:
            case False{}:
              %Equal.sym(Maybe<&2, A.CypherValue>, val(rewrite(~hook, Some{A.expr_list{x <> rest}}, db, u, p), A.expr_list{x <> rest}, db, u), list_items(x <> rest, together(item_kids(~hook, x <> rest, db, u, p)), db, u), list_closed(~hook, db, u, p, x <> rest)) : {_ == F.either(F.sem_go(A.expr_list{x <> rest}, False{}, db, u, Some{p}), _) : Maybe<&2, A.CypherValue>}
              list_step(db, u, x, rest, rewrite(~hook, Some{x}, db, u, p), together(item_kids(~hook, rest, db, u, p)), F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_list{rest}, False{}, db, u, Some{p}), rewritten(~hook, x, False{}, db, u, p), rewritten(~hook, A.expr_list{rest}, True{}, db, u, p))
            case True{}:
              list_step(db, u, x, rest, rewrite(~hook, Some{x}, db, u, p), together(item_kids(~hook, rest, db, u, p)), F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_list{rest}, False{}, db, u, Some{p}), rewritten(~hook, x, False{}, db, u, p), rewritten(~hook, A.expr_list{rest}, True{}, db, u, p))
    case A.expr_map{+xs}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.cypher_map_entry_expr{+key, +x} <> +rest:
          match items:
            case False{}:
              %Equal.sym(Maybe<&2, A.CypherValue>, val(rewrite(~hook, Some{A.expr_map{A.cypher_map_entry_expr{key, x} <> rest}}, db, u, p), A.expr_map{A.cypher_map_entry_expr{key, x} <> rest}, db, u), map_items(A.cypher_map_entry_expr{key, x} <> rest, together(entry_kids(~hook, A.cypher_map_entry_expr{key, x} <> rest, db, u, p)), db, u), map_closed(~hook, db, u, p, A.cypher_map_entry_expr{key, x} <> rest)) : {_ == F.either(F.sem_go(A.expr_map{A.cypher_map_entry_expr{key, x} <> rest}, False{}, db, u, Some{p}), _) : Maybe<&2, A.CypherValue>}
              map_step(db, u, key, x, rest, rewrite(~hook, Some{x}, db, u, p), together(entry_kids(~hook, rest, db, u, p)), F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_map{rest}, False{}, db, u, Some{p}), rewritten(~hook, x, False{}, db, u, p), rewritten(~hook, A.expr_map{rest}, True{}, db, u, p))
            case True{}:
              map_step(db, u, key, x, rest, rewrite(~hook, Some{x}, db, u, p), together(entry_kids(~hook, rest, db, u, p)), F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_map{rest}, False{}, db, u, Some{p}), rewritten(~hook, x, False{}, db, u, p), rewritten(~hook, A.expr_map{rest}, True{}, db, u, p))
    case A.expr_list_comprehension{+variable, +list, +where_expr, +projection}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_pattern{+pattern}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_count_star{}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_star{}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_all{}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_quantifier{+kind, +variable, +list, +where_expr}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_exists{+pattern}:
      match items:
        case False{}:
          pattern_val(PE.match_pattern(pattern, db, u, p), A.expr_exists{pattern}, db, u)
        case True{}:
          {==}
    case A.expr_exists_subquery{+tokens}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_count_subquery{+tokens}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_reduce{+accumulator, +init, +variable, +list, +expression}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}

# --- an expression without patterns, and the values of the semantics without patterns ---

def left_false(a: Bool, b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case True{}:
      h
    case False{}:
      {==}

def right_false(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case True{}:
      Equal.cong(Bool, Bool, c => Bool.pick(Bool, c, b, False{}), True{}, False{}, h)
    case False{}:
      h

def not_bare(-x: Maybe<&2, A.CypherValue>, -y: Maybe<&2, A.CypherValue>, h: {True{} == False{} : Bool}) -> {x == y : Maybe<&2, A.CypherValue>}:
  Equal.cong(Bool, Maybe<&2, A.CypherValue>, c => Bool.pick(Maybe<&2, A.CypherValue>, c, x, y), True{}, False{}, h)

def bare_truth(+e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, h0: {F.sem_go(e, False{}, db, u, None{}) == F.either(F.sem_go(e, False{}, db, u, Some{p}), F.sem_go(e, False{}, db, u, None{})) : Maybe<&2, A.CypherValue>}, h: {PX.maybe_has_pattern(Some{e}) == False{} : Bool}) -> {F.sem_go(e, False{}, db, u, None{}) == F.either(F.truth_of(Some{p}, e, F.sem_go(e, False{}, db, u, Some{p}), db, u), F.sem_go(e, False{}, db, u, None{})) : Maybe<&2, A.CypherValue>}:
  match e:
    case A.expr_literal{+value}:
      h0
    case A.expr_variable{+name}:
      h0
    case A.expr_parameter{+name}:
      h0
    case A.expr_property{+base, +name}:
      h0
    case A.expr_label_test{+base, +label}:
      h0
    case A.expr_index{+base, +index}:
      h0
    case A.expr_slice{+base, +start, +stop, +step}:
      h0
    case A.expr_unary{+op, +arg}:
      h0
    case A.expr_binary{+op, +left, +right}:
      h0
    case A.expr_function{+name, +xs, +distinct}:
      h0
    case A.expr_case{+input, +branches, +fallback}:
      h0
    case A.expr_list{+xs}:
      h0
    case A.expr_map{+xs}:
      h0
    case A.expr_list_comprehension{+variable, +list, +where_expr, +projection}:
      h0
    case A.expr_pattern{+pattern}:
      not_bare(F.sem_go(A.expr_pattern{pattern}, False{}, db, u, None{}), F.either(F.truth_of(Some{p}, A.expr_pattern{pattern}, F.sem_go(A.expr_pattern{pattern}, False{}, db, u, Some{p}), db, u), F.sem_go(A.expr_pattern{pattern}, False{}, db, u, None{})), h)
    case A.expr_count_star{}:
      h0
    case A.expr_star{}:
      h0
    case A.expr_all{}:
      h0
    case A.expr_quantifier{+kind, +variable, +list, +where_expr}:
      h0
    case A.expr_exists{+pattern}:
      h0
    case A.expr_exists_subquery{+tokens}:
      h0
    case A.expr_count_subquery{+tokens}:
      h0
    case A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}:
      h0
    case A.expr_reduce{+accumulator, +init, +variable, +list, +expression}:
      h0

def bare_operand(logic: Bool, +e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, h0: {F.sem_go(e, False{}, db, u, None{}) == F.either(F.sem_go(e, False{}, db, u, Some{p}), F.sem_go(e, False{}, db, u, None{})) : Maybe<&2, A.CypherValue>}, h: {PX.maybe_has_pattern(Some{e}) == False{} : Bool}) -> {F.sem_go(e, False{}, db, u, None{}) == F.either(F.operand_of(Some{p}, logic, e, F.sem_go(e, False{}, db, u, Some{p}), db, u), F.sem_go(e, False{}, db, u, None{})) : Maybe<&2, A.CypherValue>}:
  match logic:
    case True{}:
      bare_truth(e, db, u, p, h0, h)
    case False{}:
      h0

def Bare(items: Bool, +e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> Type:
  match items:
    case False{}:
      {F.sem_go(e, False{}, db, u, None{}) == F.either(F.sem_go(e, False{}, db, u, Some{p}), F.sem_go(e, False{}, db, u, None{})) : Maybe<&2, A.CypherValue>}
    case True{}:
      match e:
        case A.expr_literal{+value}:
          {0n == 0n : Nat}
        case A.expr_variable{+name}:
          {0n == 0n : Nat}
        case A.expr_parameter{+name}:
          {0n == 0n : Nat}
        case A.expr_property{+base, +name}:
          {0n == 0n : Nat}
        case A.expr_label_test{+base, +label}:
          {0n == 0n : Nat}
        case A.expr_index{+base, +index}:
          {0n == 0n : Nat}
        case A.expr_slice{+base, +start, +stop, +step}:
          {0n == 0n : Nat}
        case A.expr_unary{+op, +arg}:
          {0n == 0n : Nat}
        case A.expr_binary{+op, +left, +right}:
          {0n == 0n : Nat}
        case A.expr_function{+name, +xs, +distinct}:
          {F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, None{}) == F.either(F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, Some{p}), F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, None{})) : Maybe<&2, A.CypherValue>}
        case A.expr_case{+input, +branches, +fallback}:
          {0n == 0n : Nat}
        case A.expr_list{+xs}:
          {0n == 0n : Nat}
        case A.expr_map{+xs}:
          {0n == 0n : Nat}
        case A.expr_list_comprehension{+variable, +list, +where_expr, +projection}:
          {0n == 0n : Nat}
        case A.expr_pattern{+pattern}:
          {0n == 0n : Nat}
        case A.expr_count_star{}:
          {0n == 0n : Nat}
        case A.expr_star{}:
          {0n == 0n : Nat}
        case A.expr_all{}:
          {0n == 0n : Nat}
        case A.expr_quantifier{+kind, +variable, +list, +where_expr}:
          {0n == 0n : Nat}
        case A.expr_exists{+pattern}:
          {0n == 0n : Nat}
        case A.expr_exists_subquery{+tokens}:
          {0n == 0n : Nat}
        case A.expr_count_subquery{+tokens}:
          {0n == 0n : Nat}
        case A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}:
          {0n == 0n : Nat}
        case A.expr_reduce{+accumulator, +init, +variable, +list, +expression}:
          {0n == 0n : Nat}

def bare(e: A.CypherExpr, items: Bool, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +h: {PX.maybe_has_pattern(Some{e}) == False{} : Bool}) -> Bare(items, e, db, u, p):
  match e:
    case A.expr_literal{+value}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_variable{+name}:
      match items:
        case False{}:
          same(F.record_get(name, u))
        case True{}:
          {==}
    case A.expr_parameter{+name}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_property{+base, +name}:
      match items:
        case False{}:
          mono_key(name, F.sem_go(base, False{}, db, u, Some{p}), F.sem_go(base, False{}, db, u, None{}), bare(base, False{}, db, u, p, h))
        case True{}:
          {==}
    case A.expr_label_test{+base, +label}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_index{+base, +index}:
      match items:
        case False{}:
          mono_index(F.sem_go(base, False{}, db, u, Some{p}), F.sem_go(base, False{}, db, u, None{}), F.sem_go(index, False{}, db, u, Some{p}), F.sem_go(index, False{}, db, u, None{}), bare(base, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{base}), PX.maybe_has_pattern(Some{index}), h)), bare(index, False{}, db, u, p, right_false(PX.maybe_has_pattern(Some{base}), PX.maybe_has_pattern(Some{index}), h)))
        case True{}:
          {==}
    case A.expr_slice{+base, +start, +stop, +step}:
      match start:
        case None{}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      mono_slice_nn(F.sem_go(base, False{}, db, u, Some{p}), F.sem_go(base, False{}, db, u, None{}), bare(base, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{base}), Bool.or(False{}, Bool.or(False{}, False{})), h)))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
            case Some{+t}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      mono_slice_ns(F.sem_go(base, False{}, db, u, Some{p}), F.sem_go(base, False{}, db, u, None{}), F.sem_go(t, False{}, db, u, Some{p}), F.sem_go(t, False{}, db, u, None{}), bare(base, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{base}), Bool.or(False{}, Bool.or(PX.maybe_has_pattern(Some{t}), False{})), h)), bare(t, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{t}), False{}, right_false(False{}, Bool.or(PX.maybe_has_pattern(Some{t}), False{}), right_false(PX.maybe_has_pattern(Some{base}), Bool.or(False{}, Bool.or(PX.maybe_has_pattern(Some{t}), False{})), h)))))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
        case Some{+s}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      mono_slice_sn(F.sem_go(base, False{}, db, u, Some{p}), F.sem_go(base, False{}, db, u, None{}), F.sem_go(s, False{}, db, u, Some{p}), F.sem_go(s, False{}, db, u, None{}), bare(base, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{base}), Bool.or(PX.maybe_has_pattern(Some{s}), Bool.or(False{}, False{})), h)), bare(s, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{s}), Bool.or(False{}, False{}), right_false(PX.maybe_has_pattern(Some{base}), Bool.or(PX.maybe_has_pattern(Some{s}), Bool.or(False{}, False{})), h))))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
            case Some{+t}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      mono_slice_ss(F.sem_go(base, False{}, db, u, Some{p}), F.sem_go(base, False{}, db, u, None{}), F.sem_go(s, False{}, db, u, Some{p}), F.sem_go(s, False{}, db, u, None{}), F.sem_go(t, False{}, db, u, Some{p}), F.sem_go(t, False{}, db, u, None{}), bare(base, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{base}), Bool.or(PX.maybe_has_pattern(Some{s}), Bool.or(PX.maybe_has_pattern(Some{t}), False{})), h)), bare(s, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{s}), Bool.or(PX.maybe_has_pattern(Some{t}), False{}), right_false(PX.maybe_has_pattern(Some{base}), Bool.or(PX.maybe_has_pattern(Some{s}), Bool.or(PX.maybe_has_pattern(Some{t}), False{})), h))), bare(t, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{t}), False{}, right_false(PX.maybe_has_pattern(Some{s}), Bool.or(PX.maybe_has_pattern(Some{t}), False{}), right_false(PX.maybe_has_pattern(Some{base}), Bool.or(PX.maybe_has_pattern(Some{s}), Bool.or(PX.maybe_has_pattern(Some{t}), False{})), h)))))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
    case A.expr_unary{+op, +arg}:
      match op:
        case A.unary_not{}:
          match items:
            case False{}:
              mono_not(F.truth_of(Some{p}, arg, F.sem_go(arg, False{}, db, u, Some{p}), db, u), F.sem_go(arg, False{}, db, u, None{}), bare_truth(arg, db, u, p, bare(arg, False{}, db, u, p, h), h))
            case True{}:
              {==}
        case A.unary_plus{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.unary_minus{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
    case A.expr_binary{+op, +left, +right}:
      match items:
        case False{}:
          mono_binary(op, F.operand_of(Some{p}, F.is_logic(op), left, F.sem_go(left, False{}, db, u, Some{p}), db, u), F.sem_go(left, False{}, db, u, None{}), F.operand_of(Some{p}, F.is_logic(op), right, F.sem_go(right, False{}, db, u, Some{p}), db, u), F.sem_go(right, False{}, db, u, None{}), bare_operand(F.is_logic(op), left, db, u, p, bare(left, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{left}), PX.maybe_has_pattern(Some{right}), h)), left_false(PX.maybe_has_pattern(Some{left}), PX.maybe_has_pattern(Some{right}), h)), bare_operand(F.is_logic(op), right, db, u, p, bare(right, False{}, db, u, p, right_false(PX.maybe_has_pattern(Some{left}), PX.maybe_has_pattern(Some{right}), h)), right_false(PX.maybe_has_pattern(Some{left}), PX.maybe_has_pattern(Some{right}), h)))
        case True{}:
          {==}
    case A.expr_function{+name, +xs, +distinct}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              same(F.fn_of(name, distinct, db, Some{A.cypher_list{Nil{}}}))
            case True{}:
              {==}
        case +x <> +rest:
          match items:
            case False{}:
              mono_call(name, distinct, db, F.v_cons(F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, Some{p})), F.v_cons(F.sem_go(x, False{}, db, u, None{}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, None{})), mono_cons(F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(x, False{}, db, u, None{}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, Some{p}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, None{}), bare(x, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{x}), PX.maybe_has_pattern(Some{A.expr_function{name, rest, distinct}}), h)), bare(A.expr_function{name, rest, distinct}, True{}, db, u, p, right_false(PX.maybe_has_pattern(Some{x}), PX.maybe_has_pattern(Some{A.expr_function{name, rest, distinct}}), h))))
            case True{}:
              mono_cons(F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(x, False{}, db, u, None{}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, Some{p}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, None{}), bare(x, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{x}), PX.maybe_has_pattern(Some{A.expr_function{name, rest, distinct}}), h)), bare(A.expr_function{name, rest, distinct}, True{}, db, u, p, right_false(PX.maybe_has_pattern(Some{x}), PX.maybe_has_pattern(Some{A.expr_function{name, rest, distinct}}), h)))
    case A.expr_case{+input, +branches, +fallback}:
      match input:
        case Some{x}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case None{}:
          match branches:
            case Nil{}:
              match fallback:
                case None{}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
                case Some{+f}:
                  match items:
                    case False{}:
                      bare(f, False{}, db, u, p, h)
                    case True{}:
                      {==}
            case A.cypher_case_branch{copy, +when, +then} <> +rest:
              match copy:
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
                case None{}:
                  match items:
                    case False{}:
                      mono_case(F.truth_of(Some{p}, when, F.sem_go(when, False{}, db, u, Some{p}), db, u), F.sem_go(when, False{}, db, u, None{}), F.sem_go(then, False{}, db, u, Some{p}), F.sem_go(then, False{}, db, u, None{}), F.sem_go(A.expr_case{None{}, rest, fallback}, False{}, db, u, Some{p}), F.sem_go(A.expr_case{None{}, rest, fallback}, False{}, db, u, None{}), bare_truth(when, db, u, p, bare(when, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{when}), Bool.or(PX.maybe_has_pattern(Some{then}), PX.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}})), h)), left_false(PX.maybe_has_pattern(Some{when}), Bool.or(PX.maybe_has_pattern(Some{then}), PX.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}})), h)), bare(then, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{then}), PX.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}}), right_false(PX.maybe_has_pattern(Some{when}), Bool.or(PX.maybe_has_pattern(Some{then}), PX.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}})), h))), bare(A.expr_case{None{}, rest, fallback}, False{}, db, u, p, right_false(PX.maybe_has_pattern(Some{then}), PX.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}}), right_false(PX.maybe_has_pattern(Some{when}), Bool.or(PX.maybe_has_pattern(Some{then}), PX.maybe_has_pattern(Some{A.expr_case{None{}, rest, fallback}})), h))))
                    case True{}:
                      {==}
    case A.expr_list{+xs}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case +x <> +rest:
          match items:
            case False{}:
              mono_cons(F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(x, False{}, db, u, None{}), F.sem_go(A.expr_list{rest}, False{}, db, u, Some{p}), F.sem_go(A.expr_list{rest}, False{}, db, u, None{}), bare(x, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{x}), PX.maybe_has_pattern(Some{A.expr_list{rest}}), h)), bare(A.expr_list{rest}, False{}, db, u, p, right_false(PX.maybe_has_pattern(Some{x}), PX.maybe_has_pattern(Some{A.expr_list{rest}}), h)))
            case True{}:
              {==}
    case A.expr_map{+xs}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.cypher_map_entry_expr{+key, +x} <> +rest:
          match items:
            case False{}:
              mono_put(key, F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(x, False{}, db, u, None{}), F.sem_go(A.expr_map{rest}, False{}, db, u, Some{p}), F.sem_go(A.expr_map{rest}, False{}, db, u, None{}), bare(x, False{}, db, u, p, left_false(PX.maybe_has_pattern(Some{x}), PX.maybe_has_pattern(Some{A.expr_map{rest}}), h)), bare(A.expr_map{rest}, False{}, db, u, p, right_false(PX.maybe_has_pattern(Some{x}), PX.maybe_has_pattern(Some{A.expr_map{rest}}), h)))
            case True{}:
              {==}
    case A.expr_list_comprehension{+variable, +list, +where_expr, +projection}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_pattern{+pattern}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_count_star{}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_star{}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_all{}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_quantifier{+kind, +variable, +list, +where_expr}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_exists{+pattern}:
      match items:
        case False{}:
          not_bare(None{}, F.either(F.has_match_in(PE.match_pattern(pattern, db, u, p)), None{}), h)
        case True{}:
          {==}
    case A.expr_exists_subquery{+tokens}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_count_subquery{+tokens}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_reduce{+accumulator, +init, +variable, +list, +expression}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}

def extends_truth(+e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, h0: {F.sem_go(e, False{}, db, u, Some{p}) == F.either(F.sem_go(e, False{}, db, u, None{}), F.sem_go(e, False{}, db, u, Some{p})) : Maybe<&2, A.CypherValue>}) -> {F.truth_of(Some{p}, e, F.sem_go(e, False{}, db, u, Some{p}), db, u) == F.either(F.sem_go(e, False{}, db, u, None{}), F.truth_of(Some{p}, e, F.sem_go(e, False{}, db, u, Some{p}), db, u)) : Maybe<&2, A.CypherValue>}:
  match e:
    case A.expr_literal{+value}:
      h0
    case A.expr_variable{+name}:
      h0
    case A.expr_parameter{+name}:
      h0
    case A.expr_property{+base, +name}:
      h0
    case A.expr_label_test{+base, +label}:
      h0
    case A.expr_index{+base, +index}:
      h0
    case A.expr_slice{+base, +start, +stop, +step}:
      h0
    case A.expr_unary{+op, +arg}:
      h0
    case A.expr_binary{+op, +left, +right}:
      h0
    case A.expr_function{+name, +xs, +distinct}:
      h0
    case A.expr_case{+input, +branches, +fallback}:
      h0
    case A.expr_list{+xs}:
      h0
    case A.expr_map{+xs}:
      h0
    case A.expr_list_comprehension{+variable, +list, +where_expr, +projection}:
      h0
    case A.expr_pattern{+pattern}:
      {==}
    case A.expr_count_star{}:
      h0
    case A.expr_star{}:
      h0
    case A.expr_all{}:
      h0
    case A.expr_quantifier{+kind, +variable, +list, +where_expr}:
      h0
    case A.expr_exists{+pattern}:
      h0
    case A.expr_exists_subquery{+tokens}:
      h0
    case A.expr_count_subquery{+tokens}:
      h0
    case A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}:
      h0
    case A.expr_reduce{+accumulator, +init, +variable, +list, +expression}:
      h0

def extends_operand(logic: Bool, +e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, h0: {F.sem_go(e, False{}, db, u, Some{p}) == F.either(F.sem_go(e, False{}, db, u, None{}), F.sem_go(e, False{}, db, u, Some{p})) : Maybe<&2, A.CypherValue>}) -> {F.operand_of(Some{p}, logic, e, F.sem_go(e, False{}, db, u, Some{p}), db, u) == F.either(F.sem_go(e, False{}, db, u, None{}), F.operand_of(Some{p}, logic, e, F.sem_go(e, False{}, db, u, Some{p}), db, u)) : Maybe<&2, A.CypherValue>}:
  match logic:
    case True{}:
      extends_truth(e, db, u, p, h0)
    case False{}:
      h0

def Extends(items: Bool, +e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> Type:
  match items:
    case False{}:
      {F.sem_go(e, False{}, db, u, Some{p}) == F.either(F.sem_go(e, False{}, db, u, None{}), F.sem_go(e, False{}, db, u, Some{p})) : Maybe<&2, A.CypherValue>}
    case True{}:
      match e:
        case A.expr_literal{+value}:
          {0n == 0n : Nat}
        case A.expr_variable{+name}:
          {0n == 0n : Nat}
        case A.expr_parameter{+name}:
          {0n == 0n : Nat}
        case A.expr_property{+base, +name}:
          {0n == 0n : Nat}
        case A.expr_label_test{+base, +label}:
          {0n == 0n : Nat}
        case A.expr_index{+base, +index}:
          {0n == 0n : Nat}
        case A.expr_slice{+base, +start, +stop, +step}:
          {0n == 0n : Nat}
        case A.expr_unary{+op, +arg}:
          {0n == 0n : Nat}
        case A.expr_binary{+op, +left, +right}:
          {0n == 0n : Nat}
        case A.expr_function{+name, +xs, +distinct}:
          {F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, Some{p}) == F.either(F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, None{}), F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, Some{p})) : Maybe<&2, A.CypherValue>}
        case A.expr_case{+input, +branches, +fallback}:
          {0n == 0n : Nat}
        case A.expr_list{+xs}:
          {0n == 0n : Nat}
        case A.expr_map{+xs}:
          {0n == 0n : Nat}
        case A.expr_list_comprehension{+variable, +list, +where_expr, +projection}:
          {0n == 0n : Nat}
        case A.expr_pattern{+pattern}:
          {0n == 0n : Nat}
        case A.expr_count_star{}:
          {0n == 0n : Nat}
        case A.expr_star{}:
          {0n == 0n : Nat}
        case A.expr_all{}:
          {0n == 0n : Nat}
        case A.expr_quantifier{+kind, +variable, +list, +where_expr}:
          {0n == 0n : Nat}
        case A.expr_exists{+pattern}:
          {0n == 0n : Nat}
        case A.expr_exists_subquery{+tokens}:
          {0n == 0n : Nat}
        case A.expr_count_subquery{+tokens}:
          {0n == 0n : Nat}
        case A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}:
          {0n == 0n : Nat}
        case A.expr_reduce{+accumulator, +init, +variable, +list, +expression}:
          {0n == 0n : Nat}

def extends(e: A.CypherExpr, items: Bool, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> Extends(items, e, db, u, p):
  match e:
    case A.expr_literal{+value}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_variable{+name}:
      match items:
        case False{}:
          same(F.record_get(name, u))
        case True{}:
          {==}
    case A.expr_parameter{+name}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_property{+base, +name}:
      match items:
        case False{}:
          mono_key(name, F.sem_go(base, False{}, db, u, None{}), F.sem_go(base, False{}, db, u, Some{p}), extends(base, False{}, db, u, p))
        case True{}:
          {==}
    case A.expr_label_test{+base, +label}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_index{+base, +index}:
      match items:
        case False{}:
          mono_index(F.sem_go(base, False{}, db, u, None{}), F.sem_go(base, False{}, db, u, Some{p}), F.sem_go(index, False{}, db, u, None{}), F.sem_go(index, False{}, db, u, Some{p}), extends(base, False{}, db, u, p), extends(index, False{}, db, u, p))
        case True{}:
          {==}
    case A.expr_slice{+base, +start, +stop, +step}:
      match start:
        case None{}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      mono_slice_nn(F.sem_go(base, False{}, db, u, None{}), F.sem_go(base, False{}, db, u, Some{p}), extends(base, False{}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
            case Some{+t}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      mono_slice_ns(F.sem_go(base, False{}, db, u, None{}), F.sem_go(base, False{}, db, u, Some{p}), F.sem_go(t, False{}, db, u, None{}), F.sem_go(t, False{}, db, u, Some{p}), extends(base, False{}, db, u, p), extends(t, False{}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
        case Some{+s}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      mono_slice_sn(F.sem_go(base, False{}, db, u, None{}), F.sem_go(base, False{}, db, u, Some{p}), F.sem_go(s, False{}, db, u, None{}), F.sem_go(s, False{}, db, u, Some{p}), extends(base, False{}, db, u, p), extends(s, False{}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
            case Some{+t}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      mono_slice_ss(F.sem_go(base, False{}, db, u, None{}), F.sem_go(base, False{}, db, u, Some{p}), F.sem_go(s, False{}, db, u, None{}), F.sem_go(s, False{}, db, u, Some{p}), F.sem_go(t, False{}, db, u, None{}), F.sem_go(t, False{}, db, u, Some{p}), extends(base, False{}, db, u, p), extends(s, False{}, db, u, p), extends(t, False{}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
    case A.expr_unary{+op, +arg}:
      match op:
        case A.unary_not{}:
          match items:
            case False{}:
              mono_not(F.sem_go(arg, False{}, db, u, None{}), F.truth_of(Some{p}, arg, F.sem_go(arg, False{}, db, u, Some{p}), db, u), extends_truth(arg, db, u, p, extends(arg, False{}, db, u, p)))
            case True{}:
              {==}
        case A.unary_plus{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.unary_minus{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
    case A.expr_binary{+op, +left, +right}:
      match items:
        case False{}:
          mono_binary(op, F.sem_go(left, False{}, db, u, None{}), F.operand_of(Some{p}, F.is_logic(op), left, F.sem_go(left, False{}, db, u, Some{p}), db, u), F.sem_go(right, False{}, db, u, None{}), F.operand_of(Some{p}, F.is_logic(op), right, F.sem_go(right, False{}, db, u, Some{p}), db, u), extends_operand(F.is_logic(op), left, db, u, p, extends(left, False{}, db, u, p)), extends_operand(F.is_logic(op), right, db, u, p, extends(right, False{}, db, u, p)))
        case True{}:
          {==}
    case A.expr_function{+name, +xs, +distinct}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              same(F.fn_of(name, distinct, db, Some{A.cypher_list{Nil{}}}))
            case True{}:
              {==}
        case +x <> +rest:
          match items:
            case False{}:
              mono_call(name, distinct, db, F.v_cons(F.sem_go(x, False{}, db, u, None{}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, None{})), F.v_cons(F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, Some{p})), mono_cons(F.sem_go(x, False{}, db, u, None{}), F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, None{}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, Some{p}), extends(x, False{}, db, u, p), extends(A.expr_function{name, rest, distinct}, True{}, db, u, p)))
            case True{}:
              mono_cons(F.sem_go(x, False{}, db, u, None{}), F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, None{}), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, Some{p}), extends(x, False{}, db, u, p), extends(A.expr_function{name, rest, distinct}, True{}, db, u, p))
    case A.expr_case{+input, +branches, +fallback}:
      match input:
        case Some{x}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case None{}:
          match branches:
            case Nil{}:
              match fallback:
                case None{}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
                case Some{+f}:
                  match items:
                    case False{}:
                      extends(f, False{}, db, u, p)
                    case True{}:
                      {==}
            case A.cypher_case_branch{copy, +when, +then} <> +rest:
              match copy:
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
                case None{}:
                  match items:
                    case False{}:
                      mono_case(F.sem_go(when, False{}, db, u, None{}), F.truth_of(Some{p}, when, F.sem_go(when, False{}, db, u, Some{p}), db, u), F.sem_go(then, False{}, db, u, None{}), F.sem_go(then, False{}, db, u, Some{p}), F.sem_go(A.expr_case{None{}, rest, fallback}, False{}, db, u, None{}), F.sem_go(A.expr_case{None{}, rest, fallback}, False{}, db, u, Some{p}), extends_truth(when, db, u, p, extends(when, False{}, db, u, p)), extends(then, False{}, db, u, p), extends(A.expr_case{None{}, rest, fallback}, False{}, db, u, p))
                    case True{}:
                      {==}
    case A.expr_list{+xs}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case +x <> +rest:
          match items:
            case False{}:
              mono_cons(F.sem_go(x, False{}, db, u, None{}), F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_list{rest}, False{}, db, u, None{}), F.sem_go(A.expr_list{rest}, False{}, db, u, Some{p}), extends(x, False{}, db, u, p), extends(A.expr_list{rest}, False{}, db, u, p))
            case True{}:
              {==}
    case A.expr_map{+xs}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.cypher_map_entry_expr{+key, +x} <> +rest:
          match items:
            case False{}:
              mono_put(key, F.sem_go(x, False{}, db, u, None{}), F.sem_go(x, False{}, db, u, Some{p}), F.sem_go(A.expr_map{rest}, False{}, db, u, None{}), F.sem_go(A.expr_map{rest}, False{}, db, u, Some{p}), extends(x, False{}, db, u, p), extends(A.expr_map{rest}, False{}, db, u, p))
            case True{}:
              {==}
    case A.expr_list_comprehension{+variable, +list, +where_expr, +projection}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_pattern{+pattern}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_count_star{}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_star{}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_all{}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_quantifier{+kind, +variable, +list, +where_expr}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_exists{+pattern}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_exists_subquery{+tokens}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_count_subquery{+tokens}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_pattern_comprehension{+variable, +pattern, +where_expr, +projection}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_reduce{+accumulator, +init, +variable, +list, +expression}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}

# --- the laws --------------------------------------------------------------------------------

# an answer that has the values of t has those of s, if t has them
def carried(s: Maybe<&2, A.CypherValue>, -t: Maybe<&2, A.CypherValue>, -got: R.CypherEval<A.CypherValue>, h: {t == F.either(s, t) : Maybe<&2, A.CypherValue>}, g: {got == L.defined_as(t, got) : R.CypherEval<A.CypherValue>}) -> {got == L.defined_as(s, got) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{v}:
      %h : {got == L.defined_as(_, got) : R.CypherEval<A.CypherValue>}
      g

# the rewritten expression evaluated
def evaluated(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, r: R.CypherEval<Maybe<&2, A.CypherExpr>>, +e: A.CypherExpr, +s: Maybe<&2, A.CypherValue>, h: {val(r, e, db, u) == F.either(s, val(r, e, db, u)) : Maybe<&2, A.CypherValue>}) -> {PX.subst_value(r, Some{e}, PX.subst_context{db, u, p}) == L.defined_as(s, PX.subst_value(r, Some{e}, PX.subst_context{db, u, p})) : R.CypherEval<A.CypherValue>}:
  match r:
    case R.eval_error{+error}:
      %Equal.sym(Maybe<&2, A.CypherValue>, s, None{}, none_of(s, h)) : {R.eval_error{error} == L.defined_as(_, R.eval_error{error}) : R.CypherEval<A.CypherValue>}
      {==}
    case R.eval_ok{new}:
      match new:
        case None{}:
          carried(s, F.sem(e, db, u), E.eval(e, db, u, p), h, L.sound(e, db, u, p))
        case Some{+x}:
          carried(s, F.sem(x, db, u), E.eval(x, db, u, p), h, L.sound(x, db, u, p))

# the evaluator, which rewrites an expression only if it holds a pattern
def entered(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, c: Bool, +e: A.CypherExpr, +s: Maybe<&2, A.CypherValue>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, hr: {val(rewrite(~hook, Some{e}, db, u, p), e, db, u) == F.either(s, val(rewrite(~hook, Some{e}, db, u, p), e, db, u)) : Maybe<&2, A.CypherValue>}, hb: {c == False{} : Bool} -> {F.sem(e, db, u) == F.either(s, F.sem(e, db, u)) : Maybe<&2, A.CypherValue>}) -> {PX.subst_value(PX.subst_when(c, _ => rewrite(~hook, Some{e}, db, u, p)), Some{e}, PX.subst_context{db, u, p}) == L.defined_as(s, PX.subst_value(PX.subst_when(c, _ => rewrite(~hook, Some{e}, db, u, p)), Some{e}, PX.subst_context{db, u, p})) : R.CypherEval<A.CypherValue>}:
  match c:
    case True{}:
      evaluated(db, u, p, rewrite(~hook, Some{e}, db, u, p), e, s, hr)
    case False{}:
      carried(s, F.sem(e, db, u), E.eval(e, db, u, p), hb({==}), L.sound(e, db, u, p))

# a truth value is still the answer
def tested(s: Maybe<&2, A.CypherValue>, -got: R.CypherEval<A.CypherValue>, h: {got == L.defined_as(s, got) : R.CypherEval<A.CypherValue>}) -> {got == L.defined_as(F.on1(s, F.v_truth), got) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{v}:
      match v:
        case A.cypher_null{}:
          h
        case A.cypher_bool{True{}}:
          h
        case A.cypher_bool{False{}}:
          h
        case A.cypher_integer{x0}:
          {==}
        case A.cypher_float{x0}:
          {==}
        case A.cypher_string{x0}:
          {==}
        case A.cypher_bytes{x0}:
          {==}
        case A.cypher_date{x0}:
          {==}
        case A.cypher_time{x0, x1}:
          {==}
        case A.cypher_local_time{x0}:
          {==}
        case A.cypher_local_datetime{x0, x1}:
          {==}
        case A.cypher_datetime{x0, x1, x2, x3}:
          {==}
        case A.cypher_duration{x0}:
          {==}
        case A.cypher_point{x0}:
          {==}
        case A.cypher_list{x0}:
          {==}
        case A.cypher_map{x0}:
          {==}
        case A.cypher_node{x0}:
          {==}
        case A.cypher_relationship{x0}:
          {==}
        case A.cypher_path{x0}:
          {==}

def value_proof(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> {PX.eval_expression_with(~hook, e, db, u, p) == L.defined_as(F.value(e, db, u, p), PX.eval_expression_with(~hook, e, db, u, p)) : R.CypherEval<A.CypherValue>}:
  entered(~hook, PX.has_pattern(e), e, F.value(e, db, u, p), db, u, p, rewritten(~hook, e, False{}, db, u, p), h => bare(e, False{}, db, u, p, h))

def truth_proof(~hook: R.CypherDatabase -> List<&2, R.CypherBinding> -> PX.CypherSubquery -> List<&2, R.CypherBinding> -> R.CypherEval<PX.CypherSubqueryResult>, +e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> {PX.eval_expression_with(~hook, e, db, u, p) == L.defined_as(F.truth(e, db, u, p), PX.eval_expression_with(~hook, e, db, u, p)) : R.CypherEval<A.CypherValue>}:
  tested(F.truth_of(Some{p}, e, F.sem_go(e, False{}, db, u, Some{p}), db, u), PX.eval_expression_with(~hook, e, db, u, p), entered(~hook, PX.has_pattern(e), e, F.truth_of(Some{p}, e, F.sem_go(e, False{}, db, u, Some{p}), db, u), db, u, p, rewritten_truth(~hook, e, db, u, p, rewritten(~hook, e, False{}, db, u, p)), +h => bare_truth(e, db, u, p, bare(e, False{}, db, u, p, h), h)))

def PL.value_sound(hook, e, db, u, params):
  value_proof(~hook, e, db, u, params)

def PL.truth_sound(hook, e, db, u, params):
  truth_proof(~hook, e, db, u, params)

def PL.value_extends(e, db, u, params):
  extends(e, False{}, db, u, params)
