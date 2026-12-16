# The proof of FormalLaws.bend's law, by induction on the expression. The
# evaluator is a machine that spends fuel: each operator's lemma takes the
# claims of its operands (at the fuel the operator's steps leave them) and
# a value the semantics gives each (s: None where it gives none), and closes
# the operator's own claim by cases on those values. Lists and maps are
# proved for any items already evaluated (Claim's items mode), since the
# machine accumulates them.
#
# From "# --- fuel" on, this file is written by tools/formal_proof_gen.py.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Formal.bend as F
import ./FormalLaws.bend as L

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

# --- fuel ------------------------------------------------------------------------

def add_succ(a: Nat, -b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_succ(p, b) : {1n+Nat.add(p, 1n+b) == 1n+_ : Nat}
      {==}

def add_succ3(a: Nat, +b: Nat) -> {Nat.add(a, 3n+b) == 3n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_succ3(p, b) : {1n+Nat.add(p, 3n+b) == 1n+_ : Nat}
      {==}

def add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_zero(p) : {1n+Nat.add(p, 0n) == 1n+_ : Nat}
      {==}

def add_comm(a: Nat, +b: Nat) -> {Nat.add(a, b) == Nat.add(b, a) : Nat}:
  match a:
    case 0n:
      Equal.sym(Nat, Nat.add(b, 0n), b, add_zero(b))
    case 1n+p:
      %Equal.sym(Nat, Nat.add(b, 1n+p), 1n+Nat.add(b, p), add_succ(b, p)) : {1n+Nat.add(p, b) == _ : Nat}
      %add_comm(p, b) : {1n+Nat.add(p, b) == 1n+_ : Nat}
      {==}

def add_assoc(a: Nat, +b: Nat, +c: Nat) -> {Nat.add(a, Nat.add(b, c)) == Nat.add(Nat.add(a, b), c) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      %add_assoc(p, b, c) : {1n+Nat.add(p, Nat.add(b, c)) == 1n+_ : Nat}
      {==}

# the left operand's fuel within a binary operator's
def fuel_left(+nl: Nat, +nr: Nat, +k: Nat) -> {Nat.add(nl, 3n+Nat.add(nr, k)) == 3n+Nat.add(Nat.add(nl, nr), k) : Nat}:
  %add_assoc(nl, nr, k) : {Nat.add(nl, 3n+Nat.add(nr, k)) == 3n+_ : Nat}
  add_succ3(nl, Nat.add(nr, k))

# the right operand's
def fuel_right(+nl: Nat, +nr: Nat, +k: Nat) -> {Nat.add(nr, 1n+Nat.add(nl, k)) == 1n+Nat.add(Nat.add(nl, nr), k) : Nat}:
  %add_comm(nr, nl) : {Nat.add(nr, 1n+Nat.add(nl, k)) == 1n+Nat.add(_, k) : Nat}
  %add_assoc(nr, nl, k) : {Nat.add(nr, 1n+Nat.add(nl, k)) == 1n+_ : Nat}
  add_succ(nr, Nat.add(nl, k))

# e evaluated with fuel f
def go(f: Nat, db: R.CypherDatabase, u: List<&2, R.CypherBinding>, params: List<&2, R.CypherBinding>, e: A.CypherExpr) -> R.CypherEval<A.CypherValue>:
  E.eval_go(f, db, u, params, E.eval_expr_mode{e})

# the claim for e with fuel f
def Ok(+f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +e: A.CypherExpr) -> Type:
  {go(f, db, u, params, e) == L.defined_as(F.sem(e, u), go(f, db, u, params, e)) : R.CypherEval<A.CypherValue>}

# the claim with the fuel an operator's steps leave its operands
def up1(+e: A.CypherExpr, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +k: Nat, h: Ok(Nat.add(L.need(e), 1n+k), db, u, params, e)) -> Ok(1n+Nat.add(L.need(e), k), db, u, params, e):
  %add_succ(L.need(e), k) : Ok(_, db, u, params, e)
  h

def up_left(+e: A.CypherExpr, +nr: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +k: Nat, h: Ok(Nat.add(L.need(e), 3n+Nat.add(nr, k)), db, u, params, e)) -> Ok(3n+Nat.add(Nat.add(L.need(e), nr), k), db, u, params, e):
  %fuel_left(L.need(e), nr, k) : Ok(_, db, u, params, e)
  h

def up_right(+e: A.CypherExpr, +nl: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +k: Nat, h: Ok(Nat.add(L.need(e), 1n+Nat.add(nl, k)), db, u, params, e)) -> Ok(1n+Nat.add(Nat.add(nl, L.need(e)), k), db, u, params, e):
  %fuel_right(nl, L.need(e), k) : Ok(_, db, u, params, e)
  h

# --- NOT, IS NULL, IS NOT NULL ---------------------------------------------------

def not_ok_value(+v: A.CypherValue) -> {E.apply_unary(A.unary_not{}, v) == L.defined_as(F.v_not(v), E.apply_unary(A.unary_not{}, v)) : R.CypherEval<A.CypherValue>}:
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

def not_ok(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +arg: A.CypherExpr,
  +s: Maybe<&2, A.CypherValue>,
  +ih: {go(1n+f, db, u, params, arg) == L.defined_as(s, go(1n+f, db, u, params, arg)) : R.CypherEval<A.CypherValue>}
) -> {go(2n+f, db, u, params, A.expr_unary{A.unary_not{}, arg}) == L.defined_as(F.on1(s, F.v_not), go(2n+f, db, u, params, A.expr_unary{A.unary_not{}, arg})) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, arg), R.eval_ok{v}, ih) : {E.eval_go(1n+f, db, u, params, E.eval_unary_after{_, A.unary_not{}}) == L.defined_as(F.v_not(v), E.eval_go(1n+f, db, u, params, E.eval_unary_after{_, A.unary_not{}})) : R.CypherEval<A.CypherValue>}
      not_ok_value(v)

def is_null_ok_value(+v: A.CypherValue) -> {R.eval_ok{A.cypher_bool{E.is_null(v)}} == L.defined_as(F.v_is_null(False{}, v), R.eval_ok{A.cypher_bool{E.is_null(v)}}) : R.CypherEval<A.CypherValue>}:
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

def is_null_ok(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +arg: A.CypherExpr, +other: A.CypherExpr,
  +s: Maybe<&2, A.CypherValue>,
  +ih: {go(1n+f, db, u, params, arg) == L.defined_as(s, go(1n+f, db, u, params, arg)) : R.CypherEval<A.CypherValue>}
) -> {go(2n+f, db, u, params, A.expr_binary{A.binary_is_null{}, arg, other}) == L.defined_as(F.on1(s, v => F.v_is_null(False{}, v)), go(2n+f, db, u, params, A.expr_binary{A.binary_is_null{}, arg, other})) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, arg), R.eval_ok{v}, ih) : {E.eval_go(1n+f, db, u, params, E.eval_is_null_after{_, False{}}) == L.defined_as(F.v_is_null(False{}, v), E.eval_go(1n+f, db, u, params, E.eval_is_null_after{_, False{}})) : R.CypherEval<A.CypherValue>}
      is_null_ok_value(v)

def is_not_null_ok_value(+v: A.CypherValue) -> {R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}} == L.defined_as(F.v_is_null(True{}, v), R.eval_ok{A.cypher_bool{Bool.not(E.is_null(v))}}) : R.CypherEval<A.CypherValue>}:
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

def is_not_null_ok(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +arg: A.CypherExpr, +other: A.CypherExpr,
  +s: Maybe<&2, A.CypherValue>,
  +ih: {go(1n+f, db, u, params, arg) == L.defined_as(s, go(1n+f, db, u, params, arg)) : R.CypherEval<A.CypherValue>}
) -> {go(2n+f, db, u, params, A.expr_binary{A.binary_is_not_null{}, arg, other}) == L.defined_as(F.on1(s, v => F.v_is_null(True{}, v)), go(2n+f, db, u, params, A.expr_binary{A.binary_is_not_null{}, arg, other})) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, arg), R.eval_ok{v}, ih) : {E.eval_go(1n+f, db, u, params, E.eval_is_null_after{_, True{}}) == L.defined_as(F.v_is_null(True{}, v), E.eval_go(1n+f, db, u, params, E.eval_is_null_after{_, True{}})) : R.CypherEval<A.CypherValue>}
      is_not_null_ok_value(v)

# --- OR, AND, XOR ----------------------------------------------------------------

def or_ok_rest(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +right: A.CypherExpr,
  +sr: Maybe<&2, A.CypherValue>, +a: A.CypherValue,
  +hr: {go(1n+f, db, u, params, right) == L.defined_as(sr, go(1n+f, db, u, params, right)) : R.CypherEval<A.CypherValue>}
) -> {E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{R.eval_ok{a}, A.binary_or{}, right}) == L.defined_as(F.on2(F.v_or, Some{a}, sr), E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{R.eval_ok{a}, A.binary_or{}, right})) : R.CypherEval<A.CypherValue>}:
  match sr:
    case None{}:
      {==}
    case Some{+b}:
      match b:
        case A.cypher_null{}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_bool{True{}}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_bool{False{}}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_integer{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_float{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_string{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_bytes{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_date{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_time{+y0, +y1}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_local_time{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_local_datetime{+y0, +y1}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_duration{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_point{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_list{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_map{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_node{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_relationship{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_path{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}}) == L.defined_as(F.v_or(A.cypher_null{}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_or(A.cypher_bool{False{}}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}}) == L.defined_as(F.v_or(A.cypher_integer{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}}) == L.defined_as(F.v_or(A.cypher_float{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}}) == L.defined_as(F.v_or(A.cypher_string{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_or(A.cypher_bytes{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}}) == L.defined_as(F.v_or(A.cypher_date{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_or(A.cypher_time{x0, x1}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_or(A.cypher_local_time{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_or(A.cypher_local_datetime{x0, x1}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_or(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}}) == L.defined_as(F.v_or(A.cypher_duration{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}}) == L.defined_as(F.v_or(A.cypher_point{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}}) == L.defined_as(F.v_or(A.cypher_list{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}}) == L.defined_as(F.v_or(A.cypher_map{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}}) == L.defined_as(F.v_or(A.cypher_node{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_or(A.cypher_relationship{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}}) == L.defined_as(F.v_or(A.cypher_path{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_or{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}

def or_ok(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr,
  +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hl: {go(3n+f, db, u, params, left) == L.defined_as(sl, go(3n+f, db, u, params, left)) : R.CypherEval<A.CypherValue>},
  +hr: {go(1n+f, db, u, params, right) == L.defined_as(sr, go(1n+f, db, u, params, right)) : R.CypherEval<A.CypherValue>}
) -> {go(4n+f, db, u, params, A.expr_binary{A.binary_or{}, left, right}) == L.defined_as(F.on2(F.v_or, sl, sr), go(4n+f, db, u, params, A.expr_binary{A.binary_or{}, left, right})) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(3n+f, db, u, params, left), R.eval_ok{a}, hl) : {E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{_, A.binary_or{}, right}) == L.defined_as(F.on2(F.v_or, Some{a}, sr), E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{_, A.binary_or{}, right})) : R.CypherEval<A.CypherValue>}
      or_ok_rest(f, db, u, params, right, sr, a, hr)

def and_ok_rest(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +right: A.CypherExpr,
  +sr: Maybe<&2, A.CypherValue>, +a: A.CypherValue,
  +hr: {go(1n+f, db, u, params, right) == L.defined_as(sr, go(1n+f, db, u, params, right)) : R.CypherEval<A.CypherValue>}
) -> {E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{R.eval_ok{a}, A.binary_and{}, right}) == L.defined_as(F.on2(F.v_and, Some{a}, sr), E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{R.eval_ok{a}, A.binary_and{}, right})) : R.CypherEval<A.CypherValue>}:
  match sr:
    case None{}:
      {==}
    case Some{+b}:
      match b:
        case A.cypher_null{}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_bool{True{}}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_bool{False{}}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_integer{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_float{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_string{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_bytes{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_date{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_time{+y0, +y1}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_local_time{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_local_datetime{+y0, +y1}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_duration{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_point{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_list{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_map{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_node{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_relationship{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_path{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}}) == L.defined_as(F.v_and(A.cypher_null{}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_and(A.cypher_bool{True{}}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}}) == L.defined_as(F.v_and(A.cypher_integer{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}}) == L.defined_as(F.v_and(A.cypher_float{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}}) == L.defined_as(F.v_and(A.cypher_string{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_and(A.cypher_bytes{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}}) == L.defined_as(F.v_and(A.cypher_date{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_and(A.cypher_time{x0, x1}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_and(A.cypher_local_time{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_and(A.cypher_local_datetime{x0, x1}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_and(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}}) == L.defined_as(F.v_and(A.cypher_duration{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}}) == L.defined_as(F.v_and(A.cypher_point{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}}) == L.defined_as(F.v_and(A.cypher_list{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}}) == L.defined_as(F.v_and(A.cypher_map{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}}) == L.defined_as(F.v_and(A.cypher_node{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_and(A.cypher_relationship{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}}) == L.defined_as(F.v_and(A.cypher_path{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_and{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}

def and_ok(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr,
  +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hl: {go(3n+f, db, u, params, left) == L.defined_as(sl, go(3n+f, db, u, params, left)) : R.CypherEval<A.CypherValue>},
  +hr: {go(1n+f, db, u, params, right) == L.defined_as(sr, go(1n+f, db, u, params, right)) : R.CypherEval<A.CypherValue>}
) -> {go(4n+f, db, u, params, A.expr_binary{A.binary_and{}, left, right}) == L.defined_as(F.on2(F.v_and, sl, sr), go(4n+f, db, u, params, A.expr_binary{A.binary_and{}, left, right})) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(3n+f, db, u, params, left), R.eval_ok{a}, hl) : {E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{_, A.binary_and{}, right}) == L.defined_as(F.on2(F.v_and, Some{a}, sr), E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{_, A.binary_and{}, right})) : R.CypherEval<A.CypherValue>}
      and_ok_rest(f, db, u, params, right, sr, a, hr)

def xor_ok_rest(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +right: A.CypherExpr,
  +sr: Maybe<&2, A.CypherValue>, +a: A.CypherValue,
  +hr: {go(1n+f, db, u, params, right) == L.defined_as(sr, go(1n+f, db, u, params, right)) : R.CypherEval<A.CypherValue>}
) -> {E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{R.eval_ok{a}, A.binary_xor{}, right}) == L.defined_as(F.on2(F.v_xor, Some{a}, sr), E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{R.eval_ok{a}, A.binary_xor{}, right})) : R.CypherEval<A.CypherValue>}:
  match sr:
    case None{}:
      {==}
    case Some{+b}:
      match b:
        case A.cypher_null{}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_null{}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_null{}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_bool{True{}}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{True{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_bool{True{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_bool{False{}}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bool{False{}}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_bool{False{}}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_integer{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_integer{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_integer{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_float{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_float{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_float{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_string{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_string{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_string{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_bytes{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_bytes{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_bytes{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_date{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_date{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_date{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_time{+y0, +y1}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_time{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_time{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_local_time{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_time{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_local_time{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_local_datetime{+y0, +y1}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_local_datetime{y0, y1}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_local_datetime{y0, y1}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_datetime{y0, y1, y2, y3}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_datetime{y0, y1, y2, y3}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_duration{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_duration{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_duration{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_point{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_point{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_point{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_list{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_list{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_list{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_map{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_map{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_map{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_node{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_node{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_node{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_relationship{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_relationship{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_relationship{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
        case A.cypher_path{+y0}:
          match a:
            case A.cypher_null{}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}}) == L.defined_as(F.v_xor(A.cypher_null{}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_null{}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{True{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}}) == L.defined_as(F.v_xor(A.cypher_bool{True{}}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{True{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bool{False{}}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}}) == L.defined_as(F.v_xor(A.cypher_bool{False{}}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bool{False{}}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_integer{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}}) == L.defined_as(F.v_xor(A.cypher_integer{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_integer{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_float{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}}) == L.defined_as(F.v_xor(A.cypher_float{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_float{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_string{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}}) == L.defined_as(F.v_xor(A.cypher_string{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_string{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_bytes{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}}) == L.defined_as(F.v_xor(A.cypher_bytes{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_bytes{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_date{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}}) == L.defined_as(F.v_xor(A.cypher_date{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_date{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_time{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_time{x0, x1}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_time{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_time{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}}) == L.defined_as(F.v_xor(A.cypher_local_time{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_time{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_local_datetime{+x0, +x1}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}}) == L.defined_as(F.v_xor(A.cypher_local_datetime{x0, x1}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_local_datetime{x0, x1}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_datetime{+x0, +x1, +x2, +x3}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}}) == L.defined_as(F.v_xor(A.cypher_datetime{x0, x1, x2, x3}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_datetime{x0, x1, x2, x3}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_duration{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}}) == L.defined_as(F.v_xor(A.cypher_duration{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_duration{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_point{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}}) == L.defined_as(F.v_xor(A.cypher_point{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_point{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_list{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}}) == L.defined_as(F.v_xor(A.cypher_list{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_list{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_map{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}}) == L.defined_as(F.v_xor(A.cypher_map{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_map{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_node{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}}) == L.defined_as(F.v_xor(A.cypher_node{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_node{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_relationship{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}}) == L.defined_as(F.v_xor(A.cypher_relationship{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_relationship{x0}})) : R.CypherEval<A.CypherValue>}
              {==}
            case A.cypher_path{+x0}:
              %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, right), R.eval_ok{A.cypher_path{y0}}, hr) : {E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}}) == L.defined_as(F.v_xor(A.cypher_path{x0}, A.cypher_path{y0}), E.eval_go(1n+f, db, u, params, E.eval_binary_apply_after{_, A.binary_xor{}, A.cypher_path{x0}})) : R.CypherEval<A.CypherValue>}
              {==}

def xor_ok(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +left: A.CypherExpr, +right: A.CypherExpr,
  +sl: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hl: {go(3n+f, db, u, params, left) == L.defined_as(sl, go(3n+f, db, u, params, left)) : R.CypherEval<A.CypherValue>},
  +hr: {go(1n+f, db, u, params, right) == L.defined_as(sr, go(1n+f, db, u, params, right)) : R.CypherEval<A.CypherValue>}
) -> {go(4n+f, db, u, params, A.expr_binary{A.binary_xor{}, left, right}) == L.defined_as(F.on2(F.v_xor, sl, sr), go(4n+f, db, u, params, A.expr_binary{A.binary_xor{}, left, right})) : R.CypherEval<A.CypherValue>}:
  match sl:
    case None{}:
      {==}
    case Some{+a}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(3n+f, db, u, params, left), R.eval_ok{a}, hl) : {E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{_, A.binary_xor{}, right}) == L.defined_as(F.on2(F.v_xor, Some{a}, sr), E.eval_go(3n+f, db, u, params, E.eval_binary_left_after{_, A.binary_xor{}, right})) : R.CypherEval<A.CypherValue>}
      xor_ok_rest(f, db, u, params, right, sr, a, hr)

# --- e.k ---------------------------------------------------------------------------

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

def property_ok_value(+v: A.CypherValue, +name: String) -> {E.property_value(v, name) == L.defined_as(F.v_key(v, name), E.property_value(v, name)) : R.CypherEval<A.CypherValue>}:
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
    case A.cypher_node{+x0}:
      {==}
    case A.cypher_relationship{+x0}:
      {==}
    case A.cypher_path{+x0}:
      {==}

def property_ok(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +arg: A.CypherExpr, +name: String,
  +s: Maybe<&2, A.CypherValue>,
  +ih: {go(1n+f, db, u, params, arg) == L.defined_as(s, go(1n+f, db, u, params, arg)) : R.CypherEval<A.CypherValue>}
) -> {go(2n+f, db, u, params, A.expr_property{arg, name}) == L.defined_as(F.on1(s, v => F.v_key(v, name)), go(2n+f, db, u, params, A.expr_property{arg, name})) : R.CypherEval<A.CypherValue>}:
  match s:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, arg), R.eval_ok{v}, ih) : {E.eval_go(1n+f, db, u, params, E.eval_property_after{_, name}) == L.defined_as(F.v_key(v, name), E.eval_go(1n+f, db, u, params, E.eval_property_after{_, name})) : R.CypherEval<A.CypherValue>}
      property_ok_value(v, name)

# --- explicit lists and maps ----------------------------------------------------

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

# the list a rest of items makes, after the items already evaluated (acc,
# the last first)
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

def list_pos(rest: List<&2, A.CypherExpr>, -K: Nat) -> {Nat.add(L.need(A.expr_list{rest}), K) == 1n+pred(Nat.add(L.need(A.expr_list{rest}), K)) : Nat}:
  match rest:
    case Nil{}:
      {==}
    case item <> more:
      {==}

# the fuel of a list's items step, and of its first item
def list_fuel(+ni: Nat, +rest: List<&2, A.CypherExpr>, +k: Nat) -> {2n+pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(ni, k))) == 1n+Nat.add(Nat.add(ni, L.need(A.expr_list{rest})), k) : Nat}:
  %add_comm(L.need(A.expr_list{rest}), ni) : {2n+pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(ni, k))) == 1n+Nat.add(_, k) : Nat}
  %add_assoc(L.need(A.expr_list{rest}), ni, k) : {2n+pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(ni, k))) == 1n+_ : Nat}
  Equal.cong(Nat, Nat, z => 1n+z, 1n+pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(ni, k))), Nat.add(L.need(A.expr_list{rest}), Nat.add(ni, k)), Equal.sym(Nat, Nat.add(L.need(A.expr_list{rest}), Nat.add(ni, k)), 1n+pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(ni, k))), list_pos(rest, Nat.add(ni, k))))

def list_item_fuel(+ni: Nat, +rest: List<&2, A.CypherExpr>, +k: Nat) -> {Nat.add(ni, Nat.add(L.need(A.expr_list{rest}), k)) == 1n+pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(ni, k))) : Nat}:
  %list_pos(rest, Nat.add(ni, k)) : {Nat.add(ni, Nat.add(L.need(A.expr_list{rest}), k)) == _ : Nat}
  %Equal.sym(Nat, Nat.add(L.need(A.expr_list{rest}), Nat.add(ni, k)), Nat.add(Nat.add(L.need(A.expr_list{rest}), ni), k), add_assoc(L.need(A.expr_list{rest}), ni, k)) : {Nat.add(ni, Nat.add(L.need(A.expr_list{rest}), k)) == _ : Nat}
  %Equal.sym(Nat, Nat.add(L.need(A.expr_list{rest}), ni), Nat.add(ni, L.need(A.expr_list{rest})), add_comm(L.need(A.expr_list{rest}), ni)) : {Nat.add(ni, Nat.add(L.need(A.expr_list{rest}), k)) == Nat.add(_, k) : Nat}
  add_assoc(ni, L.need(A.expr_list{rest}), k)

def list_up_item(+e: A.CypherExpr, +rest: List<&2, A.CypherExpr>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +k: Nat, h: Ok(Nat.add(L.need(e), Nat.add(L.need(A.expr_list{rest}), k)), db, u, params, e)) -> Ok(1n+pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(L.need(e), k))), db, u, params, e):
  %list_item_fuel(L.need(e), rest, k) : Ok(_, db, u, params, e)
  h

# the map a rest of items makes, after the items already evaluated (acc,
# the last first)
def map_onto(+acc: List<&2, A.CypherMapEntry>, s: Maybe<&2, A.CypherValue>) -> Maybe<&2, A.CypherValue>:
  match s:
    case None{}:
      None{}
    case Some{w}:
      match w:
        case A.cypher_map{ws}:
          Some{A.cypher_map{List.reverse.go(&2, A.CypherMapEntry, acc, ws)}}
        case +other:
          Some{other}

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

def map_pos(rest: List<&2, A.CypherMapEntryExpr>, -K: Nat) -> {Nat.add(L.need(A.expr_map{rest}), K) == 1n+pred(Nat.add(L.need(A.expr_map{rest}), K)) : Nat}:
  match rest:
    case Nil{}:
      {==}
    case A.cypher_map_entry_expr{key, value} <> more:
      {==}

# the fuel of a map's items step, and of its first item
def map_fuel(+ni: Nat, +rest: List<&2, A.CypherMapEntryExpr>, +k: Nat) -> {2n+pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(ni, k))) == 1n+Nat.add(Nat.add(ni, L.need(A.expr_map{rest})), k) : Nat}:
  %add_comm(L.need(A.expr_map{rest}), ni) : {2n+pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(ni, k))) == 1n+Nat.add(_, k) : Nat}
  %add_assoc(L.need(A.expr_map{rest}), ni, k) : {2n+pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(ni, k))) == 1n+_ : Nat}
  Equal.cong(Nat, Nat, z => 1n+z, 1n+pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(ni, k))), Nat.add(L.need(A.expr_map{rest}), Nat.add(ni, k)), Equal.sym(Nat, Nat.add(L.need(A.expr_map{rest}), Nat.add(ni, k)), 1n+pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(ni, k))), map_pos(rest, Nat.add(ni, k))))

def map_item_fuel(+ni: Nat, +rest: List<&2, A.CypherMapEntryExpr>, +k: Nat) -> {Nat.add(ni, Nat.add(L.need(A.expr_map{rest}), k)) == 1n+pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(ni, k))) : Nat}:
  %map_pos(rest, Nat.add(ni, k)) : {Nat.add(ni, Nat.add(L.need(A.expr_map{rest}), k)) == _ : Nat}
  %Equal.sym(Nat, Nat.add(L.need(A.expr_map{rest}), Nat.add(ni, k)), Nat.add(Nat.add(L.need(A.expr_map{rest}), ni), k), add_assoc(L.need(A.expr_map{rest}), ni, k)) : {Nat.add(ni, Nat.add(L.need(A.expr_map{rest}), k)) == _ : Nat}
  %Equal.sym(Nat, Nat.add(L.need(A.expr_map{rest}), ni), Nat.add(ni, L.need(A.expr_map{rest})), add_comm(L.need(A.expr_map{rest}), ni)) : {Nat.add(ni, Nat.add(L.need(A.expr_map{rest}), k)) == Nat.add(_, k) : Nat}
  add_assoc(ni, L.need(A.expr_map{rest}), k)

def map_up_item(+e: A.CypherExpr, +rest: List<&2, A.CypherMapEntryExpr>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +k: Nat, h: Ok(Nat.add(L.need(e), Nat.add(L.need(A.expr_map{rest}), k)), db, u, params, e)) -> Ok(1n+pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(L.need(e), k))), db, u, params, e):
  %map_item_fuel(L.need(e), rest, k) : Ok(_, db, u, params, e)
  h

# the items evaluated so far, with the next one's value if it has one
def list_acc(s: Maybe<&2, A.CypherValue>, +acc: List<&2, A.CypherValue>) -> List<&2, A.CypherValue>:
  match s:
    case None{}:
      acc
    case Some{v}:
      v <> acc

def map_acc(s: Maybe<&2, A.CypherValue>, +key: String, +acc: List<&2, A.CypherMapEntry>) -> List<&2, A.CypherMapEntry>:
  match s:
    case None{}:
      acc
    case Some{v}:
      A.cypher_map_entry{key, v} <> acc

def list_step2(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +rest: List<&2, A.CypherExpr>, +acc: List<&2, A.CypherValue>,
  +sr: Maybe<&2, A.CypherValue>, +v: A.CypherValue,
  +hr: {E.eval_go(f, db, u, params, E.eval_list_items{rest, v <> acc}) == L.defined_as(list_onto(v <> acc, sr), E.eval_go(f, db, u, params, E.eval_list_items{rest, v <> acc})) : R.CypherEval<A.CypherValue>}
) -> {E.eval_go(1n+f, db, u, params, E.eval_list_item_after{R.eval_ok{v}, rest, acc}) == L.defined_as(list_onto(acc, F.v_cons(Some{v}, sr)), E.eval_go(1n+f, db, u, params, E.eval_list_item_after{R.eval_ok{v}, rest, acc})) : R.CypherEval<A.CypherValue>}:
  match sr:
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
          hr
        case A.cypher_map{+x0}:
          {==}
        case A.cypher_node{+x0}:
          {==}
        case A.cypher_relationship{+x0}:
          {==}
        case A.cypher_path{+x0}:
          {==}

def list_step(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +item: A.CypherExpr, +rest: List<&2, A.CypherExpr>, +acc: List<&2, A.CypherValue>,
  +si: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hi: {go(1n+f, db, u, params, item) == L.defined_as(si, go(1n+f, db, u, params, item)) : R.CypherEval<A.CypherValue>},
  +hr: {E.eval_go(f, db, u, params, E.eval_list_items{rest, list_acc(si, acc)}) == L.defined_as(list_onto(list_acc(si, acc), sr), E.eval_go(f, db, u, params, E.eval_list_items{rest, list_acc(si, acc)})) : R.CypherEval<A.CypherValue>}
) -> {E.eval_go(2n+f, db, u, params, E.eval_list_items{item <> rest, acc}) == L.defined_as(list_onto(acc, F.v_cons(si, sr)), E.eval_go(2n+f, db, u, params, E.eval_list_items{item <> rest, acc})) : R.CypherEval<A.CypherValue>}:
  match si:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, item), R.eval_ok{v}, hi) : {E.eval_go(1n+f, db, u, params, E.eval_list_item_after{_, rest, acc}) == L.defined_as(list_onto(acc, F.v_cons(Some{v}, sr)), E.eval_go(1n+f, db, u, params, E.eval_list_item_after{_, rest, acc})) : R.CypherEval<A.CypherValue>}
      list_step2(f, db, u, params, rest, acc, sr, v, hr)

def map_step3(
  c: Bool, +key: String, +v: A.CypherValue, +acc: List<&2, A.CypherMapEntry>, +ps: List<&2, A.CypherMapEntry>, +got: R.CypherEval<A.CypherValue>,
  +hr: {got == R.eval_ok{A.cypher_map{List.reverse.go(&2, A.CypherMapEntry, A.cypher_map_entry{key, v} <> acc, ps)}} : R.CypherEval<A.CypherValue>}
) -> {got == L.defined_as(map_onto(acc, Bool.pick(Maybe<&2, A.CypherValue>, c, None{}, Some{A.cypher_map{A.cypher_map_entry{key, v} <> ps}})), got) : R.CypherEval<A.CypherValue>}:
  match c:
    case True{}:
      {==}
    case False{}:
      hr

def map_step2(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +key: String, +rest: List<&2, A.CypherMapEntryExpr>, +acc: List<&2, A.CypherMapEntry>,
  +sr: Maybe<&2, A.CypherValue>, +v: A.CypherValue,
  +hr: {E.eval_go(f, db, u, params, E.eval_map_items{rest, A.cypher_map_entry{key, v} <> acc}) == L.defined_as(map_onto(A.cypher_map_entry{key, v} <> acc, sr), E.eval_go(f, db, u, params, E.eval_map_items{rest, A.cypher_map_entry{key, v} <> acc})) : R.CypherEval<A.CypherValue>}
) -> {E.eval_go(1n+f, db, u, params, E.eval_map_item_after{R.eval_ok{v}, key, rest, acc}) == L.defined_as(map_onto(acc, F.v_put(key, Some{v}, sr)), E.eval_go(1n+f, db, u, params, E.eval_map_item_after{R.eval_ok{v}, key, rest, acc})) : R.CypherEval<A.CypherValue>}:
  match sr:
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
          map_step3(F.pairs_has(key, x0), key, v, acc, x0, E.eval_go(f, db, u, params, E.eval_map_items{rest, A.cypher_map_entry{key, v} <> acc}), hr)
        case A.cypher_node{+x0}:
          {==}
        case A.cypher_relationship{+x0}:
          {==}
        case A.cypher_path{+x0}:
          {==}

def map_step(
  +f: Nat, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +key: String, +item: A.CypherExpr, +rest: List<&2, A.CypherMapEntryExpr>, +acc: List<&2, A.CypherMapEntry>,
  +si: Maybe<&2, A.CypherValue>, +sr: Maybe<&2, A.CypherValue>,
  +hi: {go(1n+f, db, u, params, item) == L.defined_as(si, go(1n+f, db, u, params, item)) : R.CypherEval<A.CypherValue>},
  +hr: {E.eval_go(f, db, u, params, E.eval_map_items{rest, map_acc(si, key, acc)}) == L.defined_as(map_onto(map_acc(si, key, acc), sr), E.eval_go(f, db, u, params, E.eval_map_items{rest, map_acc(si, key, acc)})) : R.CypherEval<A.CypherValue>}
) -> {E.eval_go(2n+f, db, u, params, E.eval_map_items{A.cypher_map_entry_expr{key, item} <> rest, acc}) == L.defined_as(map_onto(acc, F.v_put(key, si, sr)), E.eval_go(2n+f, db, u, params, E.eval_map_items{A.cypher_map_entry_expr{key, item} <> rest, acc})) : R.CypherEval<A.CypherValue>}:
  match si:
    case None{}:
      {==}
    case Some{+v}:
      %Equal.sym(R.CypherEval<A.CypherValue>, go(1n+f, db, u, params, item), R.eval_ok{v}, hi) : {E.eval_go(1n+f, db, u, params, E.eval_map_item_after{_, key, rest, acc}) == L.defined_as(map_onto(acc, F.v_put(key, Some{v}, sr)), E.eval_go(1n+f, db, u, params, E.eval_map_item_after{_, key, rest, acc})) : R.CypherEval<A.CypherValue>}
      map_step2(f, db, u, params, key, rest, acc, sr, v, hr)

# what is proved of e: as an expression (items: False), or as the items of a
# list or map with acc already evaluated (items: True)
def Claim(+items: Bool, +e: A.CypherExpr, +accl: List<&2, A.CypherValue>, +accm: List<&2, A.CypherMapEntry>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +k: Nat) -> Type:
  match items:
    case False{}:
      Ok(Nat.add(L.need(e), k), db, u, params, e)
    case True{}:
      match e:
        case A.expr_list{+xs}:
          {E.eval_go(pred(Nat.add(L.need(A.expr_list{xs}), k)), db, u, params, E.eval_list_items{xs, accl}) == L.defined_as(list_onto(accl, F.sem(A.expr_list{xs}, u)), E.eval_go(pred(Nat.add(L.need(A.expr_list{xs}), k)), db, u, params, E.eval_list_items{xs, accl})) : R.CypherEval<A.CypherValue>}
        case A.expr_map{+xs}:
          {E.eval_go(pred(Nat.add(L.need(A.expr_map{xs}), k)), db, u, params, E.eval_map_items{xs, accm}) == L.defined_as(map_onto(accm, F.sem(A.expr_map{xs}, u)), E.eval_go(pred(Nat.add(L.need(A.expr_map{xs}), k)), db, u, params, E.eval_map_items{xs, accm})) : R.CypherEval<A.CypherValue>}
        case _:
          {0n == 0n : Nat}

# --- every expression -------------------------------------------------------------

def sound_go(e: A.CypherExpr, items_mode: Bool, +accl: List<&2, A.CypherValue>, +accm: List<&2, A.CypherMapEntry>, +db: R.CypherDatabase, +u: List<&2, R.CypherBinding>, +params: List<&2, R.CypherBinding>, +k: Nat) -> Claim(items_mode, e, accl, accm, db, u, params, k):
  match e:
    case A.expr_literal{value}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_variable{+name}:
      match items_mode:
        case False{}:
          var_ok(name, u)
        case True{}:
          {==}
    case A.expr_parameter{name}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_property{+base, +name}:
      match items_mode:
        case False{}:
          property_ok(Nat.add(L.need(base), k), db, u, params, base, name, F.sem(base, u), up1(base, db, u, params, k, sound_go(base, False{}, Nil{}, Nil{}, db, u, params, 1n+k)))
        case True{}:
          {==}
    case A.expr_label_test{base, label}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_index{base, index}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_slice{base, start, stop, step}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_unary{op, +arg}:
      match op:
        case A.unary_not{}:
          match items_mode:
            case False{}:
              not_ok(Nat.add(L.need(arg), k), db, u, params, arg, F.sem(arg, u), up1(arg, db, u, params, k, sound_go(arg, False{}, Nil{}, Nil{}, db, u, params, 1n+k)))
            case True{}:
              {==}
        case A.unary_plus{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.unary_minus{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
    case A.expr_binary{op, +left, +right}:
      match op:
        case A.binary_or{}:
          match items_mode:
            case False{}:
              or_ok(Nat.add(Nat.add(L.need(left), L.need(right)), k), db, u, params, left, right, F.sem(left, u), F.sem(right, u), up_left(left, L.need(right), db, u, params, k, sound_go(left, False{}, Nil{}, Nil{}, db, u, params, 3n+Nat.add(L.need(right), k))), up_right(right, L.need(left), db, u, params, k, sound_go(right, False{}, Nil{}, Nil{}, db, u, params, 1n+Nat.add(L.need(left), k))))
            case True{}:
              {==}
        case A.binary_xor{}:
          match items_mode:
            case False{}:
              xor_ok(Nat.add(Nat.add(L.need(left), L.need(right)), k), db, u, params, left, right, F.sem(left, u), F.sem(right, u), up_left(left, L.need(right), db, u, params, k, sound_go(left, False{}, Nil{}, Nil{}, db, u, params, 3n+Nat.add(L.need(right), k))), up_right(right, L.need(left), db, u, params, k, sound_go(right, False{}, Nil{}, Nil{}, db, u, params, 1n+Nat.add(L.need(left), k))))
            case True{}:
              {==}
        case A.binary_and{}:
          match items_mode:
            case False{}:
              and_ok(Nat.add(Nat.add(L.need(left), L.need(right)), k), db, u, params, left, right, F.sem(left, u), F.sem(right, u), up_left(left, L.need(right), db, u, params, k, sound_go(left, False{}, Nil{}, Nil{}, db, u, params, 3n+Nat.add(L.need(right), k))), up_right(right, L.need(left), db, u, params, k, sound_go(right, False{}, Nil{}, Nil{}, db, u, params, 1n+Nat.add(L.need(left), k))))
            case True{}:
              {==}
        case A.binary_eq{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_neq{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_lt{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_le{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_gt{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_ge{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_in{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_starts_with{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_ends_with{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_contains{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_add{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_sub{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_mul{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_div{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_mod{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_pow{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.binary_is_null{}:
          match items_mode:
            case False{}:
              is_null_ok(2n+Nat.add(Nat.add(L.need(left), L.need(right)), k), db, u, params, left, right, F.sem(left, u), up_left(left, L.need(right), db, u, params, k, sound_go(left, False{}, Nil{}, Nil{}, db, u, params, 3n+Nat.add(L.need(right), k))))
            case True{}:
              {==}
        case A.binary_is_not_null{}:
          match items_mode:
            case False{}:
              is_not_null_ok(2n+Nat.add(Nat.add(L.need(left), L.need(right)), k), db, u, params, left, right, F.sem(left, u), up_left(left, L.need(right), db, u, params, k, sound_go(left, False{}, Nil{}, Nil{}, db, u, params, 3n+Nat.add(L.need(right), k))))
            case True{}:
              {==}
    case A.expr_function{name, args, distinct}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_case{input, branches, fallback}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_list{items}:
      match items:
        case Nil{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case +item <> +rest:
          match items_mode:
            case False{}:
              %list_fuel(L.need(item), rest, k) : {E.eval_go(_, db, u, params, E.eval_list_items{item <> rest, Nil{}}) == L.defined_as(F.v_cons(F.sem(item, u), F.sem(A.expr_list{rest}, u)), E.eval_go(_, db, u, params, E.eval_list_items{item <> rest, Nil{}})) : R.CypherEval<A.CypherValue>}
              %list_onto_nil(F.v_cons(F.sem(item, u), F.sem(A.expr_list{rest}, u))) : {E.eval_go(2n+pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(L.need(item), k))), db, u, params, E.eval_list_items{item <> rest, Nil{}}) == L.defined_as(_, E.eval_go(2n+pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(L.need(item), k))), db, u, params, E.eval_list_items{item <> rest, Nil{}})) : R.CypherEval<A.CypherValue>}
              list_step(pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(L.need(item), k))), db, u, params, item, rest, Nil{}, F.sem(item, u), F.sem(A.expr_list{rest}, u), list_up_item(item, rest, db, u, params, k, sound_go(item, False{}, Nil{}, Nil{}, db, u, params, Nat.add(L.need(A.expr_list{rest}), k))), sound_go(A.expr_list{rest}, True{}, list_acc(F.sem(item, u), Nil{}), Nil{}, db, u, params, Nat.add(L.need(item), k)))
            case True{}:
              %list_fuel(L.need(item), rest, k) : {E.eval_go(_, db, u, params, E.eval_list_items{item <> rest, accl}) == L.defined_as(list_onto(accl, F.v_cons(F.sem(item, u), F.sem(A.expr_list{rest}, u))), E.eval_go(_, db, u, params, E.eval_list_items{item <> rest, accl})) : R.CypherEval<A.CypherValue>}
              list_step(pred(Nat.add(L.need(A.expr_list{rest}), Nat.add(L.need(item), k))), db, u, params, item, rest, accl, F.sem(item, u), F.sem(A.expr_list{rest}, u), list_up_item(item, rest, db, u, params, k, sound_go(item, False{}, Nil{}, Nil{}, db, u, params, Nat.add(L.need(A.expr_list{rest}), k))), sound_go(A.expr_list{rest}, True{}, list_acc(F.sem(item, u), accl), Nil{}, db, u, params, Nat.add(L.need(item), k)))
    case A.expr_map{items}:
      match items:
        case Nil{}:
          match items_mode:
            case False{}:
              {==}
            case True{}:
              {==}
        case A.cypher_map_entry_expr{+key, +item} <> +rest:
          match items_mode:
            case False{}:
              %map_fuel(L.need(item), rest, k) : {E.eval_go(_, db, u, params, E.eval_map_items{A.cypher_map_entry_expr{key, item} <> rest, Nil{}}) == L.defined_as(F.v_put(key, F.sem(item, u), F.sem(A.expr_map{rest}, u)), E.eval_go(_, db, u, params, E.eval_map_items{A.cypher_map_entry_expr{key, item} <> rest, Nil{}})) : R.CypherEval<A.CypherValue>}
              %map_onto_nil(F.v_put(key, F.sem(item, u), F.sem(A.expr_map{rest}, u))) : {E.eval_go(2n+pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(L.need(item), k))), db, u, params, E.eval_map_items{A.cypher_map_entry_expr{key, item} <> rest, Nil{}}) == L.defined_as(_, E.eval_go(2n+pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(L.need(item), k))), db, u, params, E.eval_map_items{A.cypher_map_entry_expr{key, item} <> rest, Nil{}})) : R.CypherEval<A.CypherValue>}
              map_step(pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(L.need(item), k))), db, u, params, key, item, rest, Nil{}, F.sem(item, u), F.sem(A.expr_map{rest}, u), map_up_item(item, rest, db, u, params, k, sound_go(item, False{}, Nil{}, Nil{}, db, u, params, Nat.add(L.need(A.expr_map{rest}), k))), sound_go(A.expr_map{rest}, True{}, Nil{}, map_acc(F.sem(item, u), key, Nil{}), db, u, params, Nat.add(L.need(item), k)))
            case True{}:
              %map_fuel(L.need(item), rest, k) : {E.eval_go(_, db, u, params, E.eval_map_items{A.cypher_map_entry_expr{key, item} <> rest, accm}) == L.defined_as(map_onto(accm, F.v_put(key, F.sem(item, u), F.sem(A.expr_map{rest}, u))), E.eval_go(_, db, u, params, E.eval_map_items{A.cypher_map_entry_expr{key, item} <> rest, accm})) : R.CypherEval<A.CypherValue>}
              map_step(pred(Nat.add(L.need(A.expr_map{rest}), Nat.add(L.need(item), k))), db, u, params, key, item, rest, accm, F.sem(item, u), F.sem(A.expr_map{rest}, u), map_up_item(item, rest, db, u, params, k, sound_go(item, False{}, Nil{}, Nil{}, db, u, params, Nat.add(L.need(A.expr_map{rest}), k))), sound_go(A.expr_map{rest}, True{}, Nil{}, map_acc(F.sem(item, u), key, accm), db, u, params, Nat.add(L.need(item), k)))
    case A.expr_list_comprehension{variable, list, where_expr, projection}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_pattern{pattern}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_count_star{}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_star{}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_all{}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_quantifier{kind, variable, list, where_expr}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_exists{pattern}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_exists_subquery{tokens}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_count_subquery{tokens}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_pattern_comprehension{variable, pattern, where_expr, projection}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}
    case A.expr_reduce{accumulator, init, variable, list, expression}:
      match items_mode:
        case False{}:
          {==}
        case True{}:
          {==}

def L.sound(e, db, u, params, k):
  sound_go(e, False{}, Nil{}, Nil{}, db, u, params, k)
