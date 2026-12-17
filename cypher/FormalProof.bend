# The proof of FormalLaws.bend's laws, by induction on the expression, as the
# evaluator itself recurses: each operator's lemma takes the claims of its
# operands and the value the semantics gives each (s: None where it gives
# none), and closes the operator's own claim by cases on those values. A list
# literal's, a call's and a map literal's items are proved for any items
# already evaluated (Claim's items mode), since the evaluator walks them with
# the previous item's result pending.
#
# Everything after the variables is written by tools/formal_proof_gen.py.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Formal.bend as F
import ./FormalLaws.bend as L
import ./FormalStrings.bend as FS
import ./FormalStringsProof.bend as SP
import ./FormalOrder.bend as FO
import ./FormalOrderProof.bend as OP
import ./FormalIndex.bend as FI
import ./FormalIndexProof.bend as IP
import ./FormalEq.bend as FQ
import ./FormalEqProof.bend as QP
import ./Word64.bend as W

# --- variables -------------------------------------------------------------------

def var_found(m: Maybe<&2, A.CypherValue>, +name: String) -> R.CypherEval<A.CypherValue>:
  E.maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, m, R.eval_error{R.runtime_unbound_variable{name}}, value => R.eval_ok{value})

def var_pick(
  c: Bool,
  +name: String,
  +value: A.CypherValue,
  +x: Maybe<&2, A.CypherValue>,
  +y: Maybe<&2, A.CypherValue>,
  ih: {var_found(x, name) == L.defined_as(y, var_found(x, name)) : R.CypherEval<A.CypherValue>}
) -> {var_found(Bool.pick(Maybe<&2, A.CypherValue>, c, Some{value}, x), name) == L.defined_as(Bool.pick(Maybe<&2, A.CypherValue>, c, Some{value}, y), var_found(Bool.pick(Maybe<&2, A.CypherValue>, c, Some{value}, x), name)) : R.CypherEval<A.CypherValue>}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih

def var_ok(+name: String, u: List<&2, R.CypherBinding>) -> {var_found(R.env_get(name, u), name) == L.defined_as(F.record_get(name, u), var_found(R.env_get(name, u), name)) : R.CypherEval<A.CypherValue>}:
  match u:
    case Nil{}:
      {==}
    case R.cypher_binding{+key, +value} <> +rest:
      var_pick(String.eq(name, key), name, value, R.env_get(name, rest), F.record_get(name, rest), var_ok(name, rest))

# --- generated ----------------------------------------------------------------------

# e evaluated, as eval does
def go(db: R.CypherDatabase, u: List<&2, R.CypherBinding>, p: List<&2, R.CypherBinding>, e: A.CypherExpr) -> R.CypherEval<A.CypherValue>:
  E.eval_go(e, 1n, Nil{}, E.eval_expr{}, db, u, p)

# the claim for e
def Ok(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +e: A.CypherExpr) -> Type:
  {go(db, u, p, e) == L.defined_as(F.sem(e, db, u), go(db, u, p, e)) : R.CypherEval<A.CypherValue>}

# an operand's result, then k of its value
def bindv(r: R.CypherEval<A.CypherValue>, k: A.CypherValue -> R.CypherEval<A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  R.eval_bind(A.CypherValue, A.CypherValue, r, k)

# --- one operand: NOT, IS NULL, IS NOT NULL, e.k -------------------------------------

def not_value(+v: A.CypherValue) -> {E.apply_unary(A.unary_not{}, v) == L.defined_as(F.v_not(v), E.apply_unary(A.unary_not{}, v)) : R.CypherEval<A.CypherValue>}:
  match v:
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

def is_null_value(+v: A.CypherValue) -> {R.eval_ok{A.cypher_bool{E.is_null(v)}} == L.defined_as(F.v_is_null(False{}, v), R.eval_ok{A.cypher_bool{E.is_null(v)}}) : R.CypherEval<A.CypherValue>}:
  match v:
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

def is_not_null_value(+v: A.CypherValue) -> {R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}} == L.defined_as(F.v_is_null(True{}, v), R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}}) : R.CypherEval<A.CypherValue>}:
  match v:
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

def prop_found(m: Maybe<&2, A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  E.maybe_fold(A.CypherValue, R.CypherEval<A.CypherValue>, m, R.eval_ok{A.cypher_null{}}, property => R.eval_ok{property})

def prop_pick(c: Bool, +value: A.CypherValue, +x: Maybe<&2, A.CypherValue>, +w: A.CypherValue, ih: {prop_found(x) == R.eval_ok{w} : R.CypherEval<A.CypherValue>}) -> {prop_found(Bool.pick(Maybe<&2, A.CypherValue>, c, Some{value}, x)) == R.eval_ok{Bool.pick(A.CypherValue, c, value, w)} : R.CypherEval<A.CypherValue>}:
  match c:
    case True{}:
      {==}
    case False{}:
      ih

def prop_map(+name: String, entries: List<&2, A.CypherMapEntry>) -> {prop_found(R.map_get(name, entries)) == R.eval_ok{F.pairs_get(name, entries)} : R.CypherEval<A.CypherValue>}:
  match entries:
    case Nil{}:
      {==}
    case A.cypher_map_entry{+key, +value} <> +rest:
      prop_pick(String.eq(name, key), value, R.map_get(name, rest), F.pairs_get(name, rest), prop_map(name, rest))

# a property of an entity that is not deleted
def prop_alive(c: Bool, +err: R.CypherEval<A.CypherValue>, +x: R.CypherEval<A.CypherValue>, +w: A.CypherValue, h: {x == R.eval_ok{w} : R.CypherEval<A.CypherValue>}) -> {Bool.pick(R.CypherEval<A.CypherValue>, c, err, x) == L.defined_as(Bool.pick(Maybe<&2, A.CypherValue>, c, None{}, Some{w}), Bool.pick(R.CypherEval<A.CypherValue>, c, err, x)) : R.CypherEval<A.CypherValue>}:
  match c:
    case True{}:
      {==}
    case False{}:
      h

def property_value(+v: A.CypherValue, +name: String) -> {E.property_value(v, name) == L.defined_as(F.v_key(v, name), E.property_value(v, name)) : R.CypherEval<A.CypherValue>}:
  match v:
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
    case A.cypher_list{+x0}:
      {==}
    case A.cypher_map{+x0}:
      prop_map(name, x0)
    case A.cypher_node{A.cypher_node_value{+id, labels, +properties}}:
      prop_alive(String.starts_with(id, "deleted:"), E.deleted_entity_access(), prop_found(R.map_get(name, properties)), F.pairs_get(name, properties), prop_map(name, properties))
    case A.cypher_relationship{A.cypher_relationship_value{+id, kind, start, end, +properties}}:
      prop_alive(String.starts_with(id, "deleted:"), E.deleted_entity_access(), prop_found(R.map_get(name, properties)), F.pairs_get(name, properties), prop_map(name, properties))
    case A.cypher_path{+x0}:
      {==}

def not_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +arg: A.CypherExpr, +s: Maybe<&2, A.CypherValue>,
  +harg: {go(db, u, p, arg) == L.defined_as(s, go(db, u, p, arg)) : R.CypherEval<A.CypherValue>}
) -> {bindv(go(db, u, p, arg), v => E.apply_unary(A.unary_not{}, v)) == L.defined_as(F.on1(s, F.v_not), bindv(go(db, u, p, arg), v => E.apply_unary(A.unary_not{}, v))) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, arg), R.eval_ok{v}, harg) : {bindv(_, v => E.apply_unary(A.unary_not{}, v)) == L.defined_as(F.on1(Some{v}, F.v_not), bindv(_, v => E.apply_unary(A.unary_not{}, v))) : R.CypherEval<A.CypherValue>}
      not_value(v)

def is_null_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +arg: A.CypherExpr, +s: Maybe<&2, A.CypherValue>,
  +harg: {go(db, u, p, arg) == L.defined_as(s, go(db, u, p, arg)) : R.CypherEval<A.CypherValue>}
) -> {bindv(go(db, u, p, arg), v => R.eval_ok{A.cypher_bool{E.is_null(v)}}) == L.defined_as(F.on1(s, v => F.v_is_null(False{}, v)), bindv(go(db, u, p, arg), v => R.eval_ok{A.cypher_bool{E.is_null(v)}})) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, arg), R.eval_ok{v}, harg) : {bindv(_, v => R.eval_ok{A.cypher_bool{E.is_null(v)}}) == L.defined_as(F.on1(Some{v}, v => F.v_is_null(False{}, v)), bindv(_, v => R.eval_ok{A.cypher_bool{E.is_null(v)}})) : R.CypherEval<A.CypherValue>}
      is_null_value(v)

def is_not_null_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +arg: A.CypherExpr, +s: Maybe<&2, A.CypherValue>,
  +harg: {go(db, u, p, arg) == L.defined_as(s, go(db, u, p, arg)) : R.CypherEval<A.CypherValue>}
) -> {bindv(go(db, u, p, arg), v => R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}}) == L.defined_as(F.on1(s, v => F.v_is_null(True{}, v)), bindv(go(db, u, p, arg), v => R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}})) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, arg), R.eval_ok{v}, harg) : {bindv(_, v => R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}}) == L.defined_as(F.on1(Some{v}, v => F.v_is_null(True{}, v)), bindv(_, v => R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}})) : R.CypherEval<A.CypherValue>}
      is_not_null_value(v)

def property_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +arg: A.CypherExpr, +name: String, +s: Maybe<&2, A.CypherValue>,
  +harg: {go(db, u, p, arg) == L.defined_as(s, go(db, u, p, arg)) : R.CypherEval<A.CypherValue>}
) -> {bindv(go(db, u, p, arg), v => E.property_value(v, name)) == L.defined_as(F.on1(s, v => F.v_key(v, name)), bindv(go(db, u, p, arg), v => E.property_value(v, name))) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, arg), R.eval_ok{v}, harg) : {bindv(_, v => E.property_value(v, name)) == L.defined_as(F.on1(Some{v}, v => F.v_key(v, name)), bindv(_, v => E.property_value(v, name))) : R.CypherEval<A.CypherValue>}
      property_value(v, name)

def filler(s: Maybe<&2, A.CypherValue>, sr: Maybe<&2, A.CypherValue>, -f: A.CypherValue -> Maybe<&2, A.CypherValue>, -got: R.CypherEval<A.CypherValue>, h: {got == L.defined_as(F.on1(s, f), got) : R.CypherEval<A.CypherValue>}) -> {got == L.defined_as(F.on1(F.only_first(s, sr), f), got) : R.CypherEval<A.CypherValue>}:
  match sr:
    case None{}:
      {==}
    case Some{v}:
      h

# --- two operands -------------------------------------------------------------------------

# a binary operator on its operands' results: the left one first, AND and OR
# short-circuiting on it
def bin(+op: A.CypherBinaryOp, l: R.CypherEval<A.CypherValue>, r: R.CypherEval<A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  E.binary_left(l, op, lv => R.eval_bind(A.CypherValue, A.CypherValue, r, rv => E.apply_binary(op, lv, rv)))

def xor_value(+a: A.CypherValue, +b: A.CypherValue) -> {E.apply_binary(A.binary_xor{}, a, b) == L.defined_as(F.v_xor(a, b), E.apply_binary(A.binary_xor{}, a, b)) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_bool{True{}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_bool{False{}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_node{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_relationship{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{True{}}:
          {==}
        case A.cypher_bool{False{}}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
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

def or_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_or{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(F.v_or, Some{a}, sr), bin(A.binary_or{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_null{}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{True{}}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bool{False{}}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_integer{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_float{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_string{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_bytes{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_date{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_time{x0, x1}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_time{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_duration{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_point{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_list{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_map{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_node{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_relationship{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_null{}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_or, Some{A.cypher_path{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_or{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}

def or_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_or{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(F.v_or, sl, sr), bin(A.binary_or{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_or{}, _, go(db, u, p, right)) == L.defined_as(F.on2(F.v_or, Some{a}, sr), bin(A.binary_or{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      or_rest(db, u, p, right, a, sr, hright)

def and_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_and{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(F.v_and, Some{a}, sr), bin(A.binary_and{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_null{}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{True{}}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bool{False{}}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_integer{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_float{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_string{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_bytes{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_date{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_time{x0, x1}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_time{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_local_datetime{x0, x1}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_duration{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_point{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_list{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_map{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_node{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_relationship{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          match b:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_null{}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_null{}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{True{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_bool{True{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bool{False{}}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_bool{False{}}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_integer{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_integer{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_float{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_float{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_string{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_string{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_bytes{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_bytes{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_date{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_date{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_time{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_time{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_time{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_local_time{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+y0, +y1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_local_datetime{y0, y1}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+y0, +y1, +y2, +y3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_datetime{y0, y1, y2, y3}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_duration{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_duration{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_point{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_point{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_list{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_list{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_map{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_map{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_node{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_node{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_relationship{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_relationship{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+y0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{A.cypher_path{y0}}, hright) : {bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_and, Some{A.cypher_path{x0}}, Some{A.cypher_path{y0}}), bin(A.binary_and{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
              {==}

def and_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_and{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(F.v_and, sl, sr), bin(A.binary_and{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_and{}, _, go(db, u, p, right)) == L.defined_as(F.on2(F.v_and, Some{a}, sr), bin(A.binary_and{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      and_rest(db, u, p, right, a, sr, hright)

def xor_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_xor{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(F.v_xor, Some{a}, sr), bin(A.binary_xor{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_null{}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_xor{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(F.v_xor, Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_xor{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          xor_value(A.cypher_path{x0}, b)

def xor_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_xor{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(F.v_xor, sl, sr), bin(A.binary_xor{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_xor{}, _, go(db, u, p, right)) == L.defined_as(F.on2(F.v_xor, Some{a}, sr), bin(A.binary_xor{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      xor_rest(db, u, p, right, a, sr, hright)

def starts_with_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_starts_with{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(FS.v_starts_with, Some{a}, sr), bin(A.binary_starts_with{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_null{}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_starts_with{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(FS.v_starts_with, Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_starts_with{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.starts_with_value(A.cypher_path{x0}, b)

def starts_with_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_starts_with{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(FS.v_starts_with, sl, sr), bin(A.binary_starts_with{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_starts_with{}, _, go(db, u, p, right)) == L.defined_as(F.on2(FS.v_starts_with, Some{a}, sr), bin(A.binary_starts_with{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      starts_with_rest(db, u, p, right, a, sr, hright)

def ends_with_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_ends_with{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(FS.v_ends_with, Some{a}, sr), bin(A.binary_ends_with{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_null{}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ends_with{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(FS.v_ends_with, Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_ends_with{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.ends_with_value(A.cypher_path{x0}, b)

def ends_with_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_ends_with{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(FS.v_ends_with, sl, sr), bin(A.binary_ends_with{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_ends_with{}, _, go(db, u, p, right)) == L.defined_as(F.on2(FS.v_ends_with, Some{a}, sr), bin(A.binary_ends_with{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      ends_with_rest(db, u, p, right, a, sr, hright)

def contains_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_contains{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(FS.v_contains, Some{a}, sr), bin(A.binary_contains{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_null{}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_contains{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(FS.v_contains, Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_contains{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          SP.contains_value(A.cypher_path{x0}, b)

def contains_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_contains{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(FS.v_contains, sl, sr), bin(A.binary_contains{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_contains{}, _, go(db, u, p, right)) == L.defined_as(F.on2(FS.v_contains, Some{a}, sr), bin(A.binary_contains{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      contains_rest(db, u, p, right, a, sr, hright)

def lt_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_lt{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(FO.v_lt, Some{a}, sr), bin(A.binary_lt{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_null{}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_lt{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(FO.v_lt, Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_lt{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.lt_value(A.cypher_path{x0}, b)

def lt_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_lt{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(FO.v_lt, sl, sr), bin(A.binary_lt{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_lt{}, _, go(db, u, p, right)) == L.defined_as(F.on2(FO.v_lt, Some{a}, sr), bin(A.binary_lt{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      lt_rest(db, u, p, right, a, sr, hright)

def le_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_le{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(FO.v_le, Some{a}, sr), bin(A.binary_le{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_null{}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_le{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(FO.v_le, Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_le{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.le_value(A.cypher_path{x0}, b)

def le_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_le{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(FO.v_le, sl, sr), bin(A.binary_le{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_le{}, _, go(db, u, p, right)) == L.defined_as(F.on2(FO.v_le, Some{a}, sr), bin(A.binary_le{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      le_rest(db, u, p, right, a, sr, hright)

def gt_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_gt{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(FO.v_gt, Some{a}, sr), bin(A.binary_gt{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_null{}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_gt{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(FO.v_gt, Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_gt{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.gt_value(A.cypher_path{x0}, b)

def gt_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_gt{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(FO.v_gt, sl, sr), bin(A.binary_gt{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_gt{}, _, go(db, u, p, right)) == L.defined_as(F.on2(FO.v_gt, Some{a}, sr), bin(A.binary_gt{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      gt_rest(db, u, p, right, a, sr, hright)

def ge_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_ge{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(FO.v_ge, Some{a}, sr), bin(A.binary_ge{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_null{}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_ge{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(FO.v_ge, Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_ge{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          OP.ge_value(A.cypher_path{x0}, b)

def ge_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_ge{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(FO.v_ge, sl, sr), bin(A.binary_ge{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_ge{}, _, go(db, u, p, right)) == L.defined_as(F.on2(FO.v_ge, Some{a}, sr), bin(A.binary_ge{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      ge_rest(db, u, p, right, a, sr, hright)

def eq_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_eq{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(FQ.v_eq, Some{a}, sr), bin(A.binary_eq{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_null{}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_eq{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(FQ.v_eq, Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_eq{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.eq_value(A.cypher_path{x0}, b)

def eq_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_eq{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(FQ.v_eq, sl, sr), bin(A.binary_eq{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_eq{}, _, go(db, u, p, right)) == L.defined_as(F.on2(FQ.v_eq, Some{a}, sr), bin(A.binary_eq{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      eq_rest(db, u, p, right, a, sr, hright)

def neq_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_neq{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.on2(FQ.v_neq, Some{a}, sr), bin(A.binary_neq{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_null{}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_neq{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.on2(FQ.v_neq, Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_neq{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.neq_value(A.cypher_path{x0}, b)

def neq_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_neq{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.on2(FQ.v_neq, sl, sr), bin(A.binary_neq{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_neq{}, _, go(db, u, p, right)) == L.defined_as(F.on2(FQ.v_neq, Some{a}, sr), bin(A.binary_neq{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      neq_rest(db, u, p, right, a, sr, hright)

def in_rest(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +right: A.CypherExpr, +a: A.CypherValue, +sr: Maybe<&2, A.CypherValue>,
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_in{}, R.eval_ok{a}, go(db, u, p, right)) == L.defined_as(F.in_of(Some{a}, sr), bin(A.binary_in{}, R.eval_ok{a}, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match a:
    case A.cypher_null{}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_null{}}, _) == L.defined_as(F.in_of(Some{A.cypher_null{}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_null{}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_null{}, b)
    case A.cypher_bool{True{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_bool{True{}}}, _) == L.defined_as(F.in_of(Some{A.cypher_bool{True{}}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_bool{True{}}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_bool{True{}}, b)
    case A.cypher_bool{False{}}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_bool{False{}}}, _) == L.defined_as(F.in_of(Some{A.cypher_bool{False{}}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_bool{False{}}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_bool{False{}}, b)
    case A.cypher_integer{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_integer{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_integer{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_integer{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_integer{x0}, b)
    case A.cypher_float{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_float{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_float{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_float{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_float{x0}, b)
    case A.cypher_string{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_string{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_string{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_string{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_string{x0}, b)
    case A.cypher_bytes{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_bytes{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_bytes{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_bytes{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_bytes{x0}, b)
    case A.cypher_date{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_date{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_date{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_date{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_date{x0}, b)
    case A.cypher_time{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_time{x0, x1}}, _) == L.defined_as(F.in_of(Some{A.cypher_time{x0, x1}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_time{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_time{x0, x1}, b)
    case A.cypher_local_time{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_local_time{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_local_time{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_local_time{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_local_time{x0}, b)
    case A.cypher_local_datetime{+x0, +x1}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _) == L.defined_as(F.in_of(Some{A.cypher_local_datetime{x0, x1}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_local_datetime{x0, x1}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_local_datetime{x0, x1}, b)
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _) == L.defined_as(F.in_of(Some{A.cypher_datetime{x0, x1, x2, x3}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_datetime{x0, x1, x2, x3}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_datetime{x0, x1, x2, x3}, b)
    case A.cypher_duration{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_duration{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_duration{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_duration{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_duration{x0}, b)
    case A.cypher_point{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_point{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_point{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_point{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_point{x0}, b)
    case A.cypher_list{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_list{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_list{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_list{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_list{x0}, b)
    case A.cypher_map{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_map{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_map{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_map{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_map{x0}, b)
    case A.cypher_node{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_node{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_node{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_node{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_node{x0}, b)
    case A.cypher_relationship{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_relationship{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_relationship{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_relationship{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_relationship{x0}, b)
    case A.cypher_path{+x0}:
      match sr:
        case None{}:
          {==}
        case Some{+b}:
          %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, right), R.eval_ok{b}, hright) : {bin(A.binary_in{}, R.eval_ok{A.cypher_path{x0}}, _) == L.defined_as(F.in_of(Some{A.cypher_path{x0}}, Some{b}), bin(A.binary_in{}, R.eval_ok{A.cypher_path{x0}}, _)) : R.CypherEval<A.CypherValue>}
          QP.in_value(A.cypher_path{x0}, b)

def in_ok(
  +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr, +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hleft: {go(db, u, p, left) == L.defined_as(sl, go(db, u, p, left)) : R.CypherEval<A.CypherValue>},
  +hright: {go(db, u, p, right) == L.defined_as(sr, go(db, u, p, right)) : R.CypherEval<A.CypherValue>}
) -> {bin(A.binary_in{}, go(db, u, p, left), go(db, u, p, right)) == L.defined_as(F.in_of(sl, sr), bin(A.binary_in{}, go(db, u, p, left), go(db, u, p, right))) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, left), R.eval_ok{a}, hleft) : {bin(A.binary_in{}, _, go(db, u, p, right)) == L.defined_as(F.in_of(Some{a}, sr), bin(A.binary_in{}, _, go(db, u, p, right))) : R.CypherEval<A.CypherValue>}
      in_rest(db, u, p, right, a, sr, hright)

# --- e[e'] and slices --------------------------------------------------------------------

def ix(rb: R.CypherEval<A.CypherValue>, ri: R.CypherEval<A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  R.eval_bind(A.CypherValue, A.CypherValue, rb, bv => R.eval_bind(A.CypherValue, A.CypherValue, ri, iv => E.apply_index(iv, bv)))

def index_rest(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +index: A.CypherExpr, +b: A.CypherValue, +si: Maybe<&2, A.CypherValue>, +hindex: {go(db, u, p, index) == L.defined_as(si, go(db, u, p, index)) : R.CypherEval<A.CypherValue>}) -> {ix(R.eval_ok{b}, go(db, u, p, index)) == L.defined_as(F.on2(FI.v_index, Some{b}, si), ix(R.eval_ok{b}, go(db, u, p, index))) : R.CypherEval<A.CypherValue>}:
  match si:
    case None{}:
      {==}
    case Some{+i}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, index), R.eval_ok{i}, hindex) : {ix(R.eval_ok{b}, _) == L.defined_as(F.on2(FI.v_index, Some{b}, Some{i}), ix(R.eval_ok{b}, _)) : R.CypherEval<A.CypherValue>}
      IP.index_value(b, i)

def index_ok(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +base: A.CypherExpr, +index: A.CypherExpr, +sb: Maybe<&2, A.CypherValue>, +si: Maybe<&2, A.CypherValue>, +hbase: {go(db, u, p, base) == L.defined_as(sb, go(db, u, p, base)) : R.CypherEval<A.CypherValue>}, +hindex: {go(db, u, p, index) == L.defined_as(si, go(db, u, p, index)) : R.CypherEval<A.CypherValue>}) -> {ix(go(db, u, p, base), go(db, u, p, index)) == L.defined_as(F.on2(FI.v_index, sb, si), ix(go(db, u, p, base), go(db, u, p, index))) : R.CypherEval<A.CypherValue>}:
  match sb:
    case None{}:
      {==}
    case Some{+b}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, base), R.eval_ok{b}, hbase) : {ix(_, go(db, u, p, index)) == L.defined_as(F.on2(FI.v_index, Some{b}, si), ix(_, go(db, u, p, index))) : R.CypherEval<A.CypherValue>}
      index_rest(db, u, p, index, b, si, hindex)

def slice_nn(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +base: A.CypherExpr, +sb: Maybe<&2, A.CypherValue>, +hbase: {go(db, u, p, base) == L.defined_as(sb, go(db, u, p, base)) : R.CypherEval<A.CypherValue>}) -> {E.slice_after(go(db, u, p, base), _ => E.slice_omitted(), _ => E.slice_omitted(), _ => E.slice_omitted()) == L.defined_as(F.sl(sb, Some{None{}}, Some{None{}}), E.slice_after(go(db, u, p, base), _ => E.slice_omitted(), _ => E.slice_omitted(), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}:
  match sb:
    case None{}:
      {==}
    case Some{+b}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, base), R.eval_ok{b}, hbase) : {E.slice_after(_, _ => E.slice_omitted(), _ => E.slice_omitted(), _ => E.slice_omitted()) == L.defined_as(F.sl(Some{b}, Some{None{}}, Some{None{}}), E.slice_after(_, _ => E.slice_omitted(), _ => E.slice_omitted(), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}
      IP.slice_value(b, None{}, None{})

def slice_ns(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +base: A.CypherExpr, +et: A.CypherExpr, +sb: Maybe<&2, A.CypherValue>, +set: Maybe<&2, A.CypherValue>, +hbase: {go(db, u, p, base) == L.defined_as(sb, go(db, u, p, base)) : R.CypherEval<A.CypherValue>}, +het: {go(db, u, p, et) == L.defined_as(set, go(db, u, p, et)) : R.CypherEval<A.CypherValue>}) -> {E.slice_after(go(db, u, p, base), _ => E.slice_omitted(), _ => E.slice_bound_result(go(db, u, p, et)), _ => E.slice_omitted()) == L.defined_as(F.sl(sb, Some{None{}}, F.int_of(set)), E.slice_after(go(db, u, p, base), _ => E.slice_omitted(), _ => E.slice_bound_result(go(db, u, p, et)), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}:
  match sb:
    case None{}:
      {==}
    case Some{+b}:
      match set:
        case None{}:
          {==}
        case Some{+vet}:
          match vet:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{+z0}:
              {==}
            case A.cypher_integer{+net}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, base), R.eval_ok{b}, hbase) : {E.slice_after(_, _ => E.slice_omitted(), _ => E.slice_bound_result(go(db, u, p, et)), _ => E.slice_omitted()) == L.defined_as(F.sl(Some{b}, Some{None{}}, Some{Some{net}}), E.slice_after(_, _ => E.slice_omitted(), _ => E.slice_bound_result(go(db, u, p, et)), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, et), R.eval_ok{A.cypher_integer{net}}, het) : {E.slice_after(R.eval_ok{b}, _ => E.slice_omitted(), _ => E.slice_bound_result(_), _ => E.slice_omitted()) == L.defined_as(F.sl(Some{b}, Some{None{}}, Some{Some{net}}), E.slice_after(R.eval_ok{b}, _ => E.slice_omitted(), _ => E.slice_bound_result(_), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}
              IP.slice_value(b, None{}, Some{net})
            case A.cypher_float{+z0}:
              {==}
            case A.cypher_string{+z0}:
              {==}
            case A.cypher_bytes{+z0}:
              {==}
            case A.cypher_date{+z0}:
              {==}
            case A.cypher_time{+z0, +z1}:
              {==}
            case A.cypher_local_time{+z0}:
              {==}
            case A.cypher_local_datetime{+z0, +z1}:
              {==}
            case A.cypher_datetime{+z0, +z1, +z2, +z3}:
              {==}
            case A.cypher_duration{+z0}:
              {==}
            case A.cypher_point{+z0}:
              {==}
            case A.cypher_list{+z0}:
              {==}
            case A.cypher_map{+z0}:
              {==}
            case A.cypher_node{+z0}:
              {==}
            case A.cypher_relationship{+z0}:
              {==}
            case A.cypher_path{+z0}:
              {==}

def slice_sn(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +base: A.CypherExpr, +es: A.CypherExpr, +sb: Maybe<&2, A.CypherValue>, +ses: Maybe<&2, A.CypherValue>, +hbase: {go(db, u, p, base) == L.defined_as(sb, go(db, u, p, base)) : R.CypherEval<A.CypherValue>}, +hes: {go(db, u, p, es) == L.defined_as(ses, go(db, u, p, es)) : R.CypherEval<A.CypherValue>}) -> {E.slice_after(go(db, u, p, base), _ => E.slice_bound_result(go(db, u, p, es)), _ => E.slice_omitted(), _ => E.slice_omitted()) == L.defined_as(F.sl(sb, F.int_of(ses), Some{None{}}), E.slice_after(go(db, u, p, base), _ => E.slice_bound_result(go(db, u, p, es)), _ => E.slice_omitted(), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}:
  match sb:
    case None{}:
      {==}
    case Some{+b}:
      match ses:
        case None{}:
          {==}
        case Some{+ves}:
          match ves:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{+z0}:
              {==}
            case A.cypher_integer{+nes}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, base), R.eval_ok{b}, hbase) : {E.slice_after(_, _ => E.slice_bound_result(go(db, u, p, es)), _ => E.slice_omitted(), _ => E.slice_omitted()) == L.defined_as(F.sl(Some{b}, Some{Some{nes}}, Some{None{}}), E.slice_after(_, _ => E.slice_bound_result(go(db, u, p, es)), _ => E.slice_omitted(), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, es), R.eval_ok{A.cypher_integer{nes}}, hes) : {E.slice_after(R.eval_ok{b}, _ => E.slice_bound_result(_), _ => E.slice_omitted(), _ => E.slice_omitted()) == L.defined_as(F.sl(Some{b}, Some{Some{nes}}, Some{None{}}), E.slice_after(R.eval_ok{b}, _ => E.slice_bound_result(_), _ => E.slice_omitted(), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}
              IP.slice_value(b, Some{nes}, None{})
            case A.cypher_float{+z0}:
              {==}
            case A.cypher_string{+z0}:
              {==}
            case A.cypher_bytes{+z0}:
              {==}
            case A.cypher_date{+z0}:
              {==}
            case A.cypher_time{+z0, +z1}:
              {==}
            case A.cypher_local_time{+z0}:
              {==}
            case A.cypher_local_datetime{+z0, +z1}:
              {==}
            case A.cypher_datetime{+z0, +z1, +z2, +z3}:
              {==}
            case A.cypher_duration{+z0}:
              {==}
            case A.cypher_point{+z0}:
              {==}
            case A.cypher_list{+z0}:
              {==}
            case A.cypher_map{+z0}:
              {==}
            case A.cypher_node{+z0}:
              {==}
            case A.cypher_relationship{+z0}:
              {==}
            case A.cypher_path{+z0}:
              {==}

def slice_ss(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +base: A.CypherExpr, +es: A.CypherExpr, +et: A.CypherExpr, +sb: Maybe<&2, A.CypherValue>, +ses: Maybe<&2, A.CypherValue>, +set: Maybe<&2, A.CypherValue>, +hbase: {go(db, u, p, base) == L.defined_as(sb, go(db, u, p, base)) : R.CypherEval<A.CypherValue>}, +hes: {go(db, u, p, es) == L.defined_as(ses, go(db, u, p, es)) : R.CypherEval<A.CypherValue>}, +het: {go(db, u, p, et) == L.defined_as(set, go(db, u, p, et)) : R.CypherEval<A.CypherValue>}) -> {E.slice_after(go(db, u, p, base), _ => E.slice_bound_result(go(db, u, p, es)), _ => E.slice_bound_result(go(db, u, p, et)), _ => E.slice_omitted()) == L.defined_as(F.sl(sb, F.int_of(ses), F.int_of(set)), E.slice_after(go(db, u, p, base), _ => E.slice_bound_result(go(db, u, p, es)), _ => E.slice_bound_result(go(db, u, p, et)), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}:
  match sb:
    case None{}:
      {==}
    case Some{+b}:
      match ses:
        case None{}:
          {==}
        case Some{+ves}:
          match ves:
            case A.cypher_null{}:
              {==}
            case A.cypher_bool{+z0}:
              {==}
            case A.cypher_integer{+nes}:
              match set:
                case None{}:
                  {==}
                case Some{+vet}:
                  match vet:
                    case A.cypher_null{}:
                      {==}
                    case A.cypher_bool{+z0}:
                      {==}
                    case A.cypher_integer{+net}:
                      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, base), R.eval_ok{b}, hbase) : {E.slice_after(_, _ => E.slice_bound_result(go(db, u, p, es)), _ => E.slice_bound_result(go(db, u, p, et)), _ => E.slice_omitted()) == L.defined_as(F.sl(Some{b}, Some{Some{nes}}, Some{Some{net}}), E.slice_after(_, _ => E.slice_bound_result(go(db, u, p, es)), _ => E.slice_bound_result(go(db, u, p, et)), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}
                      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, es), R.eval_ok{A.cypher_integer{nes}}, hes) : {E.slice_after(R.eval_ok{b}, _ => E.slice_bound_result(_), _ => E.slice_bound_result(go(db, u, p, et)), _ => E.slice_omitted()) == L.defined_as(F.sl(Some{b}, Some{Some{nes}}, Some{Some{net}}), E.slice_after(R.eval_ok{b}, _ => E.slice_bound_result(_), _ => E.slice_bound_result(go(db, u, p, et)), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}
                      %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, et), R.eval_ok{A.cypher_integer{net}}, het) : {E.slice_after(R.eval_ok{b}, _ => E.slice_bound_result(R.eval_ok{A.cypher_integer{nes}}), _ => E.slice_bound_result(_), _ => E.slice_omitted()) == L.defined_as(F.sl(Some{b}, Some{Some{nes}}, Some{Some{net}}), E.slice_after(R.eval_ok{b}, _ => E.slice_bound_result(R.eval_ok{A.cypher_integer{nes}}), _ => E.slice_bound_result(_), _ => E.slice_omitted())) : R.CypherEval<A.CypherValue>}
                      IP.slice_value(b, Some{nes}, Some{net})
                    case A.cypher_float{+z0}:
                      {==}
                    case A.cypher_string{+z0}:
                      {==}
                    case A.cypher_bytes{+z0}:
                      {==}
                    case A.cypher_date{+z0}:
                      {==}
                    case A.cypher_time{+z0, +z1}:
                      {==}
                    case A.cypher_local_time{+z0}:
                      {==}
                    case A.cypher_local_datetime{+z0, +z1}:
                      {==}
                    case A.cypher_datetime{+z0, +z1, +z2, +z3}:
                      {==}
                    case A.cypher_duration{+z0}:
                      {==}
                    case A.cypher_point{+z0}:
                      {==}
                    case A.cypher_list{+z0}:
                      {==}
                    case A.cypher_map{+z0}:
                      {==}
                    case A.cypher_node{+z0}:
                      {==}
                    case A.cypher_relationship{+z0}:
                      {==}
                    case A.cypher_path{+z0}:
                      {==}
            case A.cypher_float{+z0}:
              {==}
            case A.cypher_string{+z0}:
              {==}
            case A.cypher_bytes{+z0}:
              {==}
            case A.cypher_date{+z0}:
              {==}
            case A.cypher_time{+z0, +z1}:
              {==}
            case A.cypher_local_time{+z0}:
              {==}
            case A.cypher_local_datetime{+z0, +z1}:
              {==}
            case A.cypher_datetime{+z0, +z1, +z2, +z3}:
              {==}
            case A.cypher_duration{+z0}:
              {==}
            case A.cypher_point{+z0}:
              {==}
            case A.cypher_list{+z0}:
              {==}
            case A.cypher_map{+z0}:
              {==}
            case A.cypher_node{+z0}:
              {==}
            case A.cypher_relationship{+z0}:
              {==}
            case A.cypher_path{+z0}:
              {==}

# --- lists, calls and maps ---------------------------------------------------------------

# the list a rest of items makes, after the items already evaluated (acc, the
# last first)
def list_onto(+acc: List<&2, A.CypherValue>, s: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match s:
    case None{}:
      None{}
    case Some{w}:
      match w:
        case A.cypher_list{ws}:
          Some{A.cypher_list{List.reverse.go(&2, A.CypherValue, acc, ws)}}
        case +other:
          Some{other}

# the entries acc (the last first) put before entries already kept
def put_all(acc: List<&2, A.CypherMapEntry>, +ws: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match acc:
    case Nil{}:
      ws
    case a <> rest:
      put_all(rest, E.map_put(a, ws))

def map_onto(+acc: List<&2, A.CypherMapEntry>, s: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match s:
    case None{}:
      None{}
    case Some{w}:
      match w:
        case A.cypher_map{ws}:
          Some{A.cypher_map{put_all(acc, ws)}}
        case +other:
          Some{other}

# the evaluator keeps a map literal's last entries after reversing them
def lw_rev(acc: List<&2, A.CypherMapEntry>, +x: List<&2, A.CypherMapEntry>) -> {E.map_last_wins(List.reverse.go(&2, A.CypherMapEntry, acc, x)) == put_all(acc, E.map_last_wins(x)) : List<&2, A.CypherMapEntry>}:
  match acc:
    case Nil{}:
      {==}
    case +a <> rest:
      lw_rev(rest, a <> x)

def has_eq(+k: String, ps: List<&2, A.CypherMapEntry>) -> {R.map_has(k, ps) == F.pairs_has(k, ps) : Bool}:
  match ps:
    case Nil{}:
      {==}
    case A.cypher_map_entry{+key, value} <> rest:
      %has_eq(k, rest) : {Bool.pick(Bool, String.eq(k, key), True{}, R.map_has(k, rest)) == Bool.pick(Bool, String.eq(k, key), True{}, _) : Bool}
      {==}

def list_onto_nil(s: Maybe<&2, A.CypherValue>) -> {list_onto(Nil{}, s) == s : Maybe<&2, A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{w}:
      match w:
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

def map_onto_nil(s: Maybe<&2, A.CypherValue>) -> {map_onto(Nil{}, s) == s : Maybe<&2, A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{w}:
      match w:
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

# one more item value v before the rest x
def cons_onto(+acc: List<&2, A.CypherValue>, +v: A.CypherValue, x: Maybe<&2, A.CypherValue>, +got: R.CypherEval<A.CypherValue>, h: {got == L.defined_as(list_onto(v <> acc, x), got) : R.CypherEval<A.CypherValue>}) -> {got == L.defined_as(list_onto(acc, F.v_cons(Some{v}, x)), got) : R.CypherEval<A.CypherValue>}:
  match x:
    case None{}:
      {==}
    case Some{w}:
      match w:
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
        case A.cypher_list{+x0}:
          h
        case A.cypher_map{+x0}:
          {==}
        case A.cypher_node{+x0}:
          {==}
        case A.cypher_relationship{+x0}:
          {==}
        case A.cypher_path{+x0}:
          {==}

def fn_cons_onto(+name: String, +distinct: Bool, +db: R.CypherDatabase, +acc: List<&2, A.CypherValue>, +v: A.CypherValue, x: Maybe<&2, A.CypherValue>, +got: R.CypherEval<A.CypherValue>, h: {got == L.defined_as(F.fn_of(name, distinct, db, list_onto(v <> acc, x)), got) : R.CypherEval<A.CypherValue>}) -> {got == L.defined_as(F.fn_of(name, distinct, db, list_onto(acc, F.v_cons(Some{v}, x))), got) : R.CypherEval<A.CypherValue>}:
  match x:
    case None{}:
      {==}
    case Some{w}:
      match w:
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
        case A.cypher_list{+x0}:
          h
        case A.cypher_map{+x0}:
          {==}
        case A.cypher_node{+x0}:
          {==}
        case A.cypher_relationship{+x0}:
          {==}
        case A.cypher_path{+x0}:
          {==}

def put_pick(c: Bool, +key: String, +v: A.CypherValue, +acc: List<&2, A.CypherMapEntry>, +ps: List<&2, A.CypherMapEntry>, +got: R.CypherEval<A.CypherValue>, h: {got == L.defined_as(Some{A.cypher_map{put_all(acc, Bool.pick(List<&2, A.CypherMapEntry>, c, ps, A.cypher_map_entry{key, v} <> ps))}}, got) : R.CypherEval<A.CypherValue>}) -> {got == L.defined_as(map_onto(acc, Bool.pick(Maybe<&2, A.CypherValue>, c, Some{A.cypher_map{ps}}, Some{A.cypher_map{A.cypher_map_entry{key, v} <> ps}})), got) : R.CypherEval<A.CypherValue>}:
  match c:
    case True{}:
      h
    case False{}:
      h

# one more entry (key, v) before the rest x
def put_onto(+acc: List<&2, A.CypherMapEntry>, +key: String, +v: A.CypherValue, x: Maybe<&2, A.CypherValue>, +got: R.CypherEval<A.CypherValue>, h: {got == L.defined_as(map_onto(A.cypher_map_entry{key, v} <> acc, x), got) : R.CypherEval<A.CypherValue>}) -> {got == L.defined_as(map_onto(acc, F.v_put(key, Some{v}, x)), got) : R.CypherEval<A.CypherValue>}:
  match x:
    case None{}:
      {==}
    case Some{w}:
      match w:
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
        case A.cypher_list{+x0}:
          {==}
        case A.cypher_map{+x0}:
          %has_eq(key, x0) : {got == L.defined_as(map_onto(acc, Bool.pick(Maybe<&2, A.CypherValue>, _, Some{A.cypher_map{x0}}, Some{A.cypher_map{A.cypher_map_entry{key, v} <> x0}})), got) : R.CypherEval<A.CypherValue>}
          put_pick(R.map_has(key, x0), key, v, acc, x0, got, h)
        case A.cypher_node{+x0}:
          {==}
        case A.cypher_relationship{+x0}:
          {==}
        case A.cypher_path{+x0}:
          {==}

def fn_res(r: R.CypherEval<A.CypherValue>) -> {r == L.defined_as(F.fn_result(r), r) : R.CypherEval<A.CypherValue>}:
  match r:
    case R.eval_ok{v}:
      {==}
    case R.eval_error{error}:
      {==}

# the call itself, once the arguments' values are ws
def fn_call(c: Bool, +u: List<&2, R.CypherBinding>, +name: String, +distinct: Bool, +ws: List<&2, A.CypherValue>, +db: R.CypherDatabase) -> {E.call_or_rand(c, u, name, distinct, ws, db) == L.defined_as(Bool.pick(Maybe<&2, A.CypherValue>, c, None{}, F.fn_result(E.apply_function(name, distinct, ws, db))), E.call_or_rand(c, u, name, distinct, ws, db)) : R.CypherEval<A.CypherValue>}:
  match c:
    case True{}:
      {==}
    case False{}:
      fn_res(E.apply_function(name, distinct, ws, db))

# what a pending item's result must be: the value the semantics gives it
def Hyp(+items: Bool, +last: R.CypherEval<A.CypherValue>, +sl: Maybe<&2, A.CypherValue>) -> Type:
  match items:
    case False{}:
      {0n == 0n : Nat}
    case True{}:
      {last == L.defined_as(sl, last) : R.CypherEval<A.CypherValue>}

# what is proved of e: its claim (items False), or, for a list literal, a call
# or a map literal holding its remaining items, the claim of the walk over
# them after the items acc (and the pending result last, of key key)
def Claim(+items: Bool, +e: A.CypherExpr, +acc: List<&2, A.CypherValue>, +accm: List<&2, A.CypherMapEntry>, +key: String, +last: R.CypherEval<A.CypherValue>, +sl: Maybe<&2, A.CypherValue>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> Type:
  match items:
    case False{}:
      Ok(db, u, p, e)
    case True{}:
      match e:
        case A.expr_list{+xs}:
          {E.eval_go(A.expr_list{xs}, 1n, Nil{}, E.eval_items{acc, last}, db, u, p) == L.defined_as(list_onto(acc, F.v_cons(sl, F.sem(A.expr_list{xs}, db, u))), E.eval_go(A.expr_list{xs}, 1n, Nil{}, E.eval_items{acc, last}, db, u, p)) : R.CypherEval<A.CypherValue>}
        case A.expr_function{+name, +xs, +distinct}:
          {E.eval_go(A.expr_function{name, xs, distinct}, 1n, Nil{}, E.eval_items{acc, last}, db, u, p) == L.defined_as(F.fn_of(name, distinct, db, list_onto(acc, F.v_cons(sl, F.sem_go(A.expr_function{name, xs, distinct}, True{}, db, u, None{})))), E.eval_go(A.expr_function{name, xs, distinct}, 1n, Nil{}, E.eval_items{acc, last}, db, u, p)) : R.CypherEval<A.CypherValue>}
        case A.expr_map{+xs}:
          {E.eval_go(A.expr_map{xs}, 1n, Nil{}, E.eval_entries{accm, key, last}, db, u, p) == L.defined_as(map_onto(accm, F.v_put(key, sl, F.sem(A.expr_map{xs}, db, u))), E.eval_go(A.expr_map{xs}, 1n, Nil{}, E.eval_entries{accm, key, last}, db, u, p)) : R.CypherEval<A.CypherValue>}
        case _:
          {0n == 0n : Nat}

# --- CASE without an input -------------------------------------------------------------

# a branch: its condition's result, then its own or the other branches'
def branch(c: R.CypherEval<A.CypherValue>, t: R.CypherEval<A.CypherValue>, r: R.CypherEval<A.CypherValue>) -> R.CypherEval<A.CypherValue>:
  R.eval_bind(A.CypherValue, A.CypherValue, c, +v => R.eval_bind(Bool, A.CypherValue, E.case_matches(None{}, v), m => E.case_next(m, _ => t, _ => r)))

# a CASE without an input is walked as it is evaluated from its start
def case_mode(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, branches: List<&2, A.CypherCaseBranch>, fallback: Maybe<&2, A.CypherExpr>) -> {go(db, u, p, A.expr_case{None{}, branches, fallback}) == E.eval_go(A.expr_case{None{}, branches, fallback}, 1n, Nil{}, E.eval_case{None{}}, db, u, p) : R.CypherEval<A.CypherValue>}:
  match branches:
    case Nil{}:
      match fallback:
        case None{}:
          {==}
        case Some{other}:
          {==}
    case A.cypher_case_branch{unused, when, then} <> rest:
      {==}

def branch_ok(+db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>, +when: A.CypherExpr, +then: A.CypherExpr, +r: R.CypherEval<A.CypherValue>, sc: Maybe<&2, A.CypherValue>, st: Maybe<&2, A.CypherValue>, sr: Maybe<&2, A.CypherValue>, hwhen: {go(db, u, p, when) == L.defined_as(sc, go(db, u, p, when)) : R.CypherEval<A.CypherValue>}, hthen: {go(db, u, p, then) == L.defined_as(st, go(db, u, p, then)) : R.CypherEval<A.CypherValue>}, hr: {r == L.defined_as(sr, r) : R.CypherEval<A.CypherValue>}) -> {branch(go(db, u, p, when), go(db, u, p, then), r) == L.defined_as(F.case_of(sc, st, sr), branch(go(db, u, p, when), go(db, u, p, then), r)) : R.CypherEval<A.CypherValue>}:
  match sc:
    case None{}:
      {==}
    case Some{A.cypher_null{}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, when), R.eval_ok{A.cypher_null{}}, hwhen) : {branch(_, go(db, u, p, then), r) == L.defined_as(F.case_of(Some{A.cypher_null{}}, Some{t}, Some{w}), branch(_, go(db, u, p, then), r)) : R.CypherEval<A.CypherValue>}
              hr
    case Some{A.cypher_bool{True{}}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, when), R.eval_ok{A.cypher_bool{True{}}}, hwhen) : {branch(_, go(db, u, p, then), r) == L.defined_as(F.case_of(Some{A.cypher_bool{True{}}}, Some{t}, Some{w}), branch(_, go(db, u, p, then), r)) : R.CypherEval<A.CypherValue>}
              hthen
    case Some{A.cypher_bool{False{}}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(db, u, p, when), R.eval_ok{A.cypher_bool{False{}}}, hwhen) : {branch(_, go(db, u, p, then), r) == L.defined_as(F.case_of(Some{A.cypher_bool{False{}}}, Some{t}, Some{w}), branch(_, go(db, u, p, then), r)) : R.CypherEval<A.CypherValue>}
              hr
    case Some{A.cypher_integer{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_float{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_string{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_bytes{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_date{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_time{+x0, +x1}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_local_time{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_local_datetime{+x0, +x1}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_datetime{+x0, +x1, +x2, +x3}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_duration{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_point{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_list{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_map{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_node{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_relationship{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}
    case Some{A.cypher_path{+x0}}:
      match st:
        case None{}:
          {==}
        case Some{+t}:
          match sr:
            case None{}:
              {==}
            case Some{+w}:
              {==}

# --- every expression ------------------------------------------------------------------

def sound_go(e: A.CypherExpr, items: Bool, +acc: List<&2, A.CypherValue>, +accm: List<&2, A.CypherMapEntry>, +key: String, +last: R.CypherEval<A.CypherValue>, +sl: Maybe<&2, A.CypherValue>, h: Hyp(items, last, sl), +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +p: List<&2, R.CypherBinding>) -> Claim(items, e, acc, accm, key, last, sl, db, u, p):
  match e:
    case A.expr_literal{value}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_variable{+name}:
      match items:
        case False{}:
          var_ok(name, u)
        case True{}:
          {==}
    case A.expr_parameter{name}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_property{+base, +name}:
      match items:
        case False{}:
          property_ok(db, u, p, base, name, F.sem(base, db, u), sound_go(base, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
        case True{}:
          {==}
    case A.expr_label_test{base, label}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_index{+base, +index}:
      match items:
        case False{}:
          index_ok(db, u, p, base, index, F.sem(base, db, u), F.sem(index, db, u), sound_go(base, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(index, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
        case True{}:
          {==}
    case A.expr_slice{+base, start, stop, step}:
      match start:
        case None{}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      slice_nn(db, u, p, base, F.sem(base, db, u), sound_go(base, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
            case Some{+et}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      slice_ns(db, u, p, base, et, F.sem(base, db, u), F.sem(et, db, u), sound_go(base, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(et, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
        case Some{+es}:
          match stop:
            case None{}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      slice_sn(db, u, p, base, es, F.sem(base, db, u), F.sem(es, db, u), sound_go(base, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(es, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
            case Some{+et}:
              match step:
                case None{}:
                  match items:
                    case False{}:
                      slice_ss(db, u, p, base, es, et, F.sem(base, db, u), F.sem(es, db, u), F.sem(et, db, u), sound_go(base, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(es, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(et, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
                    case True{}:
                      {==}
                case Some{x}:
                  match items:
                    case False{}:
                      {==}
                    case True{}:
                      {==}
    case A.expr_unary{op, +arg}:
      match op:
        case A.unary_not{}:
          match items:
            case False{}:
              not_ok(db, u, p, arg, F.sem(arg, db, u), sound_go(arg, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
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
    case A.expr_binary{op, +left, +right}:
      match op:
        case A.binary_or{}:
          match items:
            case False{}:
              or_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_xor{}:
          match items:
            case False{}:
              xor_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_and{}:
          match items:
            case False{}:
              and_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_eq{}:
          match items:
            case False{}:
              eq_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_neq{}:
          match items:
            case False{}:
              neq_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_lt{}:
          match items:
            case False{}:
              lt_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_le{}:
          match items:
            case False{}:
              le_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_gt{}:
          match items:
            case False{}:
              gt_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_ge{}:
          match items:
            case False{}:
              ge_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_in{}:
          match items:
            case False{}:
              in_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_starts_with{}:
          match items:
            case False{}:
              starts_with_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_ends_with{}:
          match items:
            case False{}:
              ends_with_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_contains{}:
          match items:
            case False{}:
              contains_ok(db, u, p, left, right, F.sem(left, db, u), F.sem(right, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(right, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
            case True{}:
              {==}
        case A.binary_add{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_sub{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_mul{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_div{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_mod{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_pow{}:
          match items:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_is_null{}:
          match items:
            case False{}:
              filler(F.sem(left, db, u), F.sem(right, db, u), v => F.v_is_null(False{}, v), go(db, u, p, A.expr_binary{A.binary_is_null{}, left, right}), is_null_ok(db, u, p, left, F.sem(left, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p)))
            case True{}:
              {==}
        case A.binary_is_not_null{}:
          match items:
            case False{}:
              filler(F.sem(left, db, u), F.sem(right, db, u), v => F.v_is_null(True{}, v), go(db, u, p, A.expr_binary{A.binary_is_not_null{}, left, right}), is_not_null_ok(db, u, p, left, F.sem(left, db, u), sound_go(left, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p)))
            case True{}:
              {==}
    case A.expr_function{+name, xs, +distinct}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              fn_call(E.is_rand_call(name, Nil{}), u, name, distinct, Nil{}, db)
            case True{}:
              match sl:
                case None{}:
                  {==}
                case Some{+v}:
                  %Equal.sym(R.CypherEval<A.CypherValue>, last, R.eval_ok{v}, h) : {E.eval_go(A.expr_function{name, Nil{}, distinct}, 1n, Nil{}, E.eval_items{acc, _}, db, u, p) == L.defined_as(F.fn_of(name, distinct, db, list_onto(acc, F.v_cons(Some{v}, F.sem_go(A.expr_function{name, Nil{}, distinct}, True{}, db, u, None{})))), E.eval_go(A.expr_function{name, Nil{}, distinct}, 1n, Nil{}, E.eval_items{acc, _}, db, u, p)) : R.CypherEval<A.CypherValue>}
                  fn_call(E.is_rand_call(name, List.reverse(&2, A.CypherValue, v <> acc)), u, name, distinct, List.reverse(&2, A.CypherValue, v <> acc), db)
        case +item <> +rest:
          match items:
            case False{}:
              %list_onto_nil(F.v_cons(F.sem(item, db, u), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, None{}))) : {E.eval_go(A.expr_function{name, rest, distinct}, 1n, Nil{}, E.eval_items{Nil{}, go(db, u, p, item)}, db, u, p) == L.defined_as(F.fn_of(name, distinct, db, _), E.eval_go(A.expr_function{name, rest, distinct}, 1n, Nil{}, E.eval_items{Nil{}, go(db, u, p, item)}, db, u, p)) : R.CypherEval<A.CypherValue>}
              sound_go(A.expr_function{name, rest, distinct}, True{}, Nil{}, Nil{}, "", go(db, u, p, item), F.sem(item, db, u), sound_go(item, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), db, u, p)
            case True{}:
              match sl:
                case None{}:
                  {==}
                case Some{+v}:
                  %Equal.sym(R.CypherEval<A.CypherValue>, last, R.eval_ok{v}, h) : {E.eval_go(A.expr_function{name, item <> rest, distinct}, 1n, Nil{}, E.eval_items{acc, _}, db, u, p) == L.defined_as(F.fn_of(name, distinct, db, list_onto(acc, F.v_cons(Some{v}, F.sem_go(A.expr_function{name, item <> rest, distinct}, True{}, db, u, None{})))), E.eval_go(A.expr_function{name, item <> rest, distinct}, 1n, Nil{}, E.eval_items{acc, _}, db, u, p)) : R.CypherEval<A.CypherValue>}
                  fn_cons_onto(name, distinct, db, acc, v, F.v_cons(F.sem(item, db, u), F.sem_go(A.expr_function{name, rest, distinct}, True{}, db, u, None{})), E.eval_go(A.expr_function{name, rest, distinct}, 1n, Nil{}, E.eval_items{v <> acc, go(db, u, p, item)}, db, u, p), sound_go(A.expr_function{name, rest, distinct}, True{}, v <> acc, Nil{}, "", go(db, u, p, item), F.sem(item, db, u), sound_go(item, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), db, u, p))
    case A.expr_case{input, branches, +fallback}:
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
                case Some{+other}:
                  match items:
                    case False{}:
                      sound_go(other, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p)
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
                      %case_mode(db, u, p, rest, fallback) : {branch(go(db, u, p, when), go(db, u, p, then), _) == L.defined_as(F.case_of(F.sem(when, db, u), F.sem(then, db, u), F.sem(A.expr_case{None{}, rest, fallback}, db, u)), branch(go(db, u, p, when), go(db, u, p, then), _)) : R.CypherEval<A.CypherValue>}
                      branch_ok(db, u, p, when, then, go(db, u, p, A.expr_case{None{}, rest, fallback}), F.sem(when, db, u), F.sem(then, db, u), F.sem(A.expr_case{None{}, rest, fallback}, db, u), sound_go(when, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(then, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), sound_go(A.expr_case{None{}, rest, fallback}, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p))
                    case True{}:
                      {==}
    case A.expr_list{xs}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              {==}
            case True{}:
              match sl:
                case None{}:
                  {==}
                case Some{+v}:
                  %Equal.sym(R.CypherEval<A.CypherValue>, last, R.eval_ok{v}, h) : {E.eval_go(A.expr_list{Nil{}}, 1n, Nil{}, E.eval_items{acc, _}, db, u, p) == L.defined_as(list_onto(acc, F.v_cons(Some{v}, F.sem(A.expr_list{Nil{}}, db, u))), E.eval_go(A.expr_list{Nil{}}, 1n, Nil{}, E.eval_items{acc, _}, db, u, p)) : R.CypherEval<A.CypherValue>}
                  {==}
        case +item <> +rest:
          match items:
            case False{}:
              %list_onto_nil(F.v_cons(F.sem(item, db, u), F.sem(A.expr_list{rest}, db, u))) : {E.eval_go(A.expr_list{rest}, 1n, Nil{}, E.eval_items{Nil{}, go(db, u, p, item)}, db, u, p) == L.defined_as(_, E.eval_go(A.expr_list{rest}, 1n, Nil{}, E.eval_items{Nil{}, go(db, u, p, item)}, db, u, p)) : R.CypherEval<A.CypherValue>}
              sound_go(A.expr_list{rest}, True{}, Nil{}, Nil{}, "", go(db, u, p, item), F.sem(item, db, u), sound_go(item, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), db, u, p)
            case True{}:
              match sl:
                case None{}:
                  {==}
                case Some{+v}:
                  %Equal.sym(R.CypherEval<A.CypherValue>, last, R.eval_ok{v}, h) : {E.eval_go(A.expr_list{item <> rest}, 1n, Nil{}, E.eval_items{acc, _}, db, u, p) == L.defined_as(list_onto(acc, F.v_cons(Some{v}, F.sem(A.expr_list{item <> rest}, db, u))), E.eval_go(A.expr_list{item <> rest}, 1n, Nil{}, E.eval_items{acc, _}, db, u, p)) : R.CypherEval<A.CypherValue>}
                  cons_onto(acc, v, F.v_cons(F.sem(item, db, u), F.sem(A.expr_list{rest}, db, u)), E.eval_go(A.expr_list{rest}, 1n, Nil{}, E.eval_items{v <> acc, go(db, u, p, item)}, db, u, p), sound_go(A.expr_list{rest}, True{}, v <> acc, Nil{}, "", go(db, u, p, item), F.sem(item, db, u), sound_go(item, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), db, u, p))
    case A.expr_map{xs}:
      match xs:
        case Nil{}:
          match items:
            case False{}:
              {==}
            case True{}:
              match sl:
                case None{}:
                  {==}
                case Some{+v}:
                  %Equal.sym(R.CypherEval<A.CypherValue>, last, R.eval_ok{v}, h) : {E.eval_go(A.expr_map{Nil{}}, 1n, Nil{}, E.eval_entries{accm, key, _}, db, u, p) == L.defined_as(map_onto(accm, F.v_put(key, Some{v}, F.sem(A.expr_map{Nil{}}, db, u))), E.eval_go(A.expr_map{Nil{}}, 1n, Nil{}, E.eval_entries{accm, key, _}, db, u, p)) : R.CypherEval<A.CypherValue>}
                  %Equal.sym(List<&2, A.CypherMapEntry>, E.map_last_wins(List.reverse.go(&2, A.CypherMapEntry, accm, [A.cypher_map_entry{key, v}])), put_all(accm, E.map_last_wins([A.cypher_map_entry{key, v}])), lw_rev(accm, [A.cypher_map_entry{key, v}])) : {R.eval_ok{A.cypher_map{_}} == L.defined_as(map_onto(accm, F.v_put(key, Some{v}, F.sem(A.expr_map{Nil{}}, db, u))), R.eval_ok{A.cypher_map{_}}) : R.CypherEval<A.CypherValue>}
                  {==}
        case A.cypher_map_entry_expr{+key2, +item} <> +rest:
          match items:
            case False{}:
              %map_onto_nil(F.v_put(key2, F.sem(item, db, u), F.sem(A.expr_map{rest}, db, u))) : {E.eval_go(A.expr_map{rest}, 1n, Nil{}, E.eval_entries{Nil{}, key2, go(db, u, p, item)}, db, u, p) == L.defined_as(_, E.eval_go(A.expr_map{rest}, 1n, Nil{}, E.eval_entries{Nil{}, key2, go(db, u, p, item)}, db, u, p)) : R.CypherEval<A.CypherValue>}
              sound_go(A.expr_map{rest}, True{}, Nil{}, Nil{}, key2, go(db, u, p, item), F.sem(item, db, u), sound_go(item, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), db, u, p)
            case True{}:
              match sl:
                case None{}:
                  {==}
                case Some{+v}:
                  %Equal.sym(R.CypherEval<A.CypherValue>, last, R.eval_ok{v}, h) : {E.eval_go(A.expr_map{A.cypher_map_entry_expr{key2, item} <> rest}, 1n, Nil{}, E.eval_entries{accm, key, _}, db, u, p) == L.defined_as(map_onto(accm, F.v_put(key, Some{v}, F.sem(A.expr_map{A.cypher_map_entry_expr{key2, item} <> rest}, db, u))), E.eval_go(A.expr_map{A.cypher_map_entry_expr{key2, item} <> rest}, 1n, Nil{}, E.eval_entries{accm, key, _}, db, u, p)) : R.CypherEval<A.CypherValue>}
                  put_onto(accm, key, v, F.v_put(key2, F.sem(item, db, u), F.sem(A.expr_map{rest}, db, u)), E.eval_go(A.expr_map{rest}, 1n, Nil{}, E.eval_entries{A.cypher_map_entry{key, v} <> accm, key2, go(db, u, p, item)}, db, u, p), sound_go(A.expr_map{rest}, True{}, Nil{}, A.cypher_map_entry{key, v} <> accm, key2, go(db, u, p, item), F.sem(item, db, u), sound_go(item, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, p), db, u, p))
    case A.expr_list_comprehension{variable, list, where_expr, projection}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_pattern{pattern}:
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
    case A.expr_quantifier{kind, variable, list, where_expr}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_exists{pattern}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_exists_subquery{tokens}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_count_subquery{tokens}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_pattern_comprehension{variable, pattern, where_expr, projection}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_reduce{accumulator, init, variable, list, expression}:
      match items:
        case False{}:
          {==}
        case True{}:
          {==}

def L.sound(e, db, u, params):
  sound_go(e, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, params)

def L.sound_default(e, db, u, params):
  sound_go(e, False{}, Nil{}, Nil{}, "", R.eval_ok{A.cypher_null{}}, None{}, {==}, db, u, params)
