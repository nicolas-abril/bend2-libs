# The proof of SpecRunSteps.unwind_step: the rows UNWIND hands on are those
# SpecQuery.UnwindClause says (each row gives a row for each item of its list,
# in order), and an error it stops at is that of the expression in one of the
# rows. The expression's answer is its meaning (FormalLaws.right_with, proved
# in FormalProof), with the evaluator's hook for subqueries, as SpecQuery.said.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Outcome.bend as O
import ./Formal.bend as F
import ./Spec.bend as S
import ./SpecBase.bend as B
import ./SpecQuery.bend as Q
import ./SpecRunSteps.bend as RS
import ./QueryEval.bend as QE
import ./PatternExprEval.bend as PX
import ./FormalLaws.bend as L
import ./FormalProof.bend as FP

def RowsR() -> Data:
  List<&2, S.Row()>

def ER() -> Data:
  R.CypherEval<RowsR()>

def EV() -> Data:
  R.CypherEval<A.CypherValue>

# --- An expression's answer is what it says -------------------------------------------------

def said_right(+e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row()) -> O.Right(Q.said(e, db, u, p), PX.eval_expression_with(~QE.subquery_hook_5, e, db, u, p)):
  L.right_with(~QE.subquery_hook_5, e, db, u, p)

def is_ok(r: EV()) -> Bool:
  match r:
    case R.eval_ok{_}:
      True{}
    case R.eval_error{_}:
      False{}

def val_of(r: EV()) -> A.CypherValue:
  match r:
    case R.eval_ok{v}:
      v
    case R.eval_error{_}:
      A.cypher_null{}

def told_ok(o: O.Outcome) -> Bool:
  match o:
    case O.gives{_}:
      True{}
    case _:
      False{}

def cat_of(o: O.Outcome) -> String:
  match o:
    case O.fails{k}:
      k
    case _:
      ""

# an error the evaluator gives is one the expression may fail with
def fails_of(o: O.Outcome, +err: R.CypherRuntimeError, h: O.Right(o, R.eval_error{err})) -> Q.Fails(o, R.error_category(err)):
  match o:
    case O.gives{+v}:
      Empty.absurd(Q.Fails(O.gives{v}, R.error_category(err)), B.no(Equal.cong(EV(), Bool, is_ok, R.eval_error{err}, R.eval_ok{v}, h)))
    case O.fails{+k}:
      Equal.sym(String, R.error_category(err), k, Equal.cong(O.Outcome, String, cat_of, O.fails{R.error_category(err)}, O.fails{k}, h))
    case O.undefined{}:
      Unit{}

# --- Rows as bags --------------------------------------------------------------------------------

def perm_refl(-T: Data, xs: List<&2, T>) -> Q.Perm<T, xs, xs>:
  match xs:
    case Nil{}:
      Q.perm_nil{{==}, {==}}
    case +x <> +rest:
      Q.perm_cons{x, rest, {==}, Nil{}, rest, {==}, perm_refl(T, rest)}

def rev_rev(+xs: RowsR(), +acc: RowsR(), +ys: RowsR()) -> {List.reverse.go(&2, S.Row(), List.reverse.go(&2, S.Row(), xs, acc), ys) == List.reverse.go(&2, S.Row(), acc, List.append(&2, S.Row(), xs, ys)) : RowsR()}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      rev_rev(rest, x <> acc, ys)

# --- A row with x set ---------------------------------------------------------------------------

def same_but.go(+a: String, +x: String, +v: A.CypherValue, +u: S.Row(), c: Bool, hc: {String.eq(a, x) == c : Bool}) -> Either<&1, &1, {String.eq(a, x) == True{} : Bool}, {F.record_get(a, u) == F.record_get(a, R.env_set_go(x, v, u)) : Maybe<&2, A.CypherValue>}>:
  match c:
    case True{}:
      Inl{hc}
    case False{}:
      Inr{Equal.sym(Maybe<&2, A.CypherValue>, F.record_get(a, R.env_set_go(x, v, u)), F.record_get(a, u), B.put_other(a, x, v, u, hc))}

def same_but(+x: String, ns: List<&2, String>, +v: A.CypherValue, +u: S.Row()) -> Q.SameBut(x, ns, u, R.env_set_go(x, v, u)):
  match ns:
    case Nil{}:
      Unit{}
    case +a <> +rest:
      (same_but.go(a, x, v, u, String.eq(a, x), {==}), same_but(x, rest, v, u))

def put_dom_in.go(+x: String, +v: A.CypherValue, +k: String, +w: A.CypherValue, +rest: S.Row(), c: Bool, hc: {String.eq(x, k) == c : Bool}, ih: {S.labels_in(S.dom(R.env_set_go(x, v, rest)), x <> S.dom(rest)) == True{} : Bool}) -> {S.labels_in(S.dom(Bool.pick(S.Row(), c, R.cypher_binding{x, v} <> rest, R.cypher_binding{k, w} <> R.env_set_go(x, v, rest))), x <> k <> S.dom(rest)) == True{} : Bool}:
  match c:
    case True{}:
      B.and_i(S.has_label(x, x <> k <> S.dom(rest)), S.labels_in(S.dom(rest), x <> k <> S.dom(rest)), B.or_l(String.eq(x, x), S.has_label(x, k <> S.dom(rest)), B.str_refl(x)), B.all_tail(S.dom(rest), x, k <> S.dom(rest), B.all_tail(S.dom(rest), k, S.dom(rest), B.all_self(S.dom(rest)))))
    case False{}:
      B.and_i(S.has_label(k, x <> k <> S.dom(rest)), S.labels_in(S.dom(R.env_set_go(x, v, rest)), x <> k <> S.dom(rest)), B.or_r(String.eq(k, x), S.has_label(k, k <> S.dom(rest)), B.or_l(String.eq(k, k), S.has_label(k, S.dom(rest)), B.str_refl(k))), B.all_trans(S.dom(R.env_set_go(x, v, rest)), x <> S.dom(rest), x <> k <> S.dom(rest), ih, B.and_i(S.has_label(x, x <> k <> S.dom(rest)), S.labels_in(S.dom(rest), x <> k <> S.dom(rest)), B.or_l(String.eq(x, x), S.has_label(x, k <> S.dom(rest)), B.str_refl(x)), B.all_tail(S.dom(rest), x, k <> S.dom(rest), B.all_tail(S.dom(rest), k, S.dom(rest), B.all_self(S.dom(rest)))))))

def put_dom_in(+x: String, +v: A.CypherValue, u: S.Row()) -> {S.labels_in(S.dom(R.env_set_go(x, v, u)), x <> S.dom(u)) == True{} : Bool}:
  match u:
    case Nil{}:
      B.and_i(S.has_label(x, [x]), True{}, B.or_l(String.eq(x, x), False{}, B.str_refl(x)), {==})
    case R.cypher_binding{+k, +w} <> +rest:
      put_dom_in.go(x, v, k, w, rest, String.eq(x, k), {==}, put_dom_in(x, v, rest))

def bound(+x: String, +v: A.CypherValue, +u: S.Row()) -> Q.Bound(x, v, u, R.env_set_go(x, v, u)):
  (same_but(x, S.dom(u), v, u), (B.put_get(x, v, u), put_dom_in(x, v, u)))

# --- The rows of one row ------------------------------------------------------------------------

def sets(+x: String, items: List<&2, A.CypherValue>, +u: S.Row()) -> RowsR():
  match items:
    case Nil{}:
      Nil{}
    case i <> rest:
      R.env_set_go(x, i, u) <> sets(x, rest, u)

def items_go(+x: String, items: List<&2, A.CypherValue>, +u: S.Row(), +acc: RowsR()) -> {QE.bind_unwind_items_go(x, items, u, acc) == List.reverse.go(&2, S.Row(), acc, sets(x, items, u)) : RowsR()}:
  match items:
    case Nil{}:
      {==}
    case +i <> +rest:
      items_go(x, rest, u, R.env_set_go(x, i, u) <> acc)

def items_bound(+x: String, items: List<&2, A.CypherValue>, +u: S.Row()) -> Q.UnwoundItems(x, items, u, sets(x, items, u)):
  match items:
    case Nil{}:
      Unit{}
    case +i <> +rest:
      (bound(x, i, u), items_bound(x, rest, u))

def vrows(+x: String, v: A.CypherValue, +u: S.Row()) -> Sigma<&1, &1, RowsR(), +us => {QE.unwind_value_rows(x, v, u) == R.eval_ok{us} : ER()} & Q.Unwound(x, v, u, us)>:
  match v:
    case A.cypher_map{+f0}:
      ([R.env_set_go(x, A.cypher_map{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_map{f0}, u), ({==}, bound(x, A.cypher_map{f0}, u)))))
    case A.cypher_node{+f0}:
      ([R.env_set_go(x, A.cypher_node{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_node{f0}, u), ({==}, bound(x, A.cypher_node{f0}, u)))))
    case A.cypher_relationship{+f0}:
      ([R.env_set_go(x, A.cypher_relationship{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_relationship{f0}, u), ({==}, bound(x, A.cypher_relationship{f0}, u)))))
    case A.cypher_list{+f0}:
      (sets(x, f0, u), (Equal.cong(RowsR(), ER(), l => R.eval_ok{l}, QE.bind_unwind_items_go(x, f0, u, Nil{}), sets(x, f0, u), items_go(x, f0, u, Nil{})), items_bound(x, f0, u)))
    case A.cypher_path{+f0}:
      ([R.env_set_go(x, A.cypher_path{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_path{f0}, u), ({==}, bound(x, A.cypher_path{f0}, u)))))
    case A.cypher_point{+f0}:
      ([R.env_set_go(x, A.cypher_point{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_point{f0}, u), ({==}, bound(x, A.cypher_point{f0}, u)))))
    case A.cypher_datetime{+f0, +f1, +f2, +f3}:
      ([R.env_set_go(x, A.cypher_datetime{f0, f1, f2, f3}, u)], ({==}, (R.env_set_go(x, A.cypher_datetime{f0, f1, f2, f3}, u), ({==}, bound(x, A.cypher_datetime{f0, f1, f2, f3}, u)))))
    case A.cypher_local_datetime{+f0, +f1}:
      ([R.env_set_go(x, A.cypher_local_datetime{f0, f1}, u)], ({==}, (R.env_set_go(x, A.cypher_local_datetime{f0, f1}, u), ({==}, bound(x, A.cypher_local_datetime{f0, f1}, u)))))
    case A.cypher_date{+f0}:
      ([R.env_set_go(x, A.cypher_date{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_date{f0}, u), ({==}, bound(x, A.cypher_date{f0}, u)))))
    case A.cypher_time{+f0, +f1}:
      ([R.env_set_go(x, A.cypher_time{f0, f1}, u)], ({==}, (R.env_set_go(x, A.cypher_time{f0, f1}, u), ({==}, bound(x, A.cypher_time{f0, f1}, u)))))
    case A.cypher_local_time{+f0}:
      ([R.env_set_go(x, A.cypher_local_time{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_local_time{f0}, u), ({==}, bound(x, A.cypher_local_time{f0}, u)))))
    case A.cypher_duration{+f0}:
      ([R.env_set_go(x, A.cypher_duration{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_duration{f0}, u), ({==}, bound(x, A.cypher_duration{f0}, u)))))
    case A.cypher_string{+f0}:
      ([R.env_set_go(x, A.cypher_string{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_string{f0}, u), ({==}, bound(x, A.cypher_string{f0}, u)))))
    case A.cypher_bytes{+f0}:
      ([R.env_set_go(x, A.cypher_bytes{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_bytes{f0}, u), ({==}, bound(x, A.cypher_bytes{f0}, u)))))
    case A.cypher_bool{+f0}:
      ([R.env_set_go(x, A.cypher_bool{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_bool{f0}, u), ({==}, bound(x, A.cypher_bool{f0}, u)))))
    case A.cypher_integer{+f0}:
      ([R.env_set_go(x, A.cypher_integer{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_integer{f0}, u), ({==}, bound(x, A.cypher_integer{f0}, u)))))
    case A.cypher_float{+f0}:
      ([R.env_set_go(x, A.cypher_float{f0}, u)], ({==}, (R.env_set_go(x, A.cypher_float{f0}, u), ({==}, bound(x, A.cypher_float{f0}, u)))))
    case A.cypher_null{}:
      (Nil{}, ({==}, {==}))

# the meaning of e in u gives the rows the evaluator unwound from its value
def unwind_of(o: O.Outcome, +x: String, +v: A.CypherValue, +u: S.Row(), +us: RowsR(), h: O.Right(o, R.eval_ok{v}), w: Q.Unwound(x, v, u, us)) -> Q.UnwindOf(o, x, u, us):
  match o:
    case O.gives{+v2}:
      %Equal.cong(EV(), A.CypherValue, val_of, R.eval_ok{v}, R.eval_ok{v2}, h) : Q.Unwound(x, _, u, us)
      w
    case O.fails{+k}:
      Empty.absurd(Q.UnwindOf(O.fails{k}, x, u, us), B.no2(Equal.cong(O.Outcome, Bool, told_ok, O.gives{v}, O.fails{k}, h)))
    case O.undefined{}:
      Unit{}

# --- The rows, one after the other --------------------------------------------------------------

def GOU(+e: A.CypherExpr, +x: String, rows: RowsR(), +db: R.CypherDatabase, +p: S.Row(), +acc: RowsR()) -> ER():
  QE.unwind_rows_go(~QE.subquery_hook_5, e, x, rows, db, p, acc, None{})

def UnwRes(+e: A.CypherExpr, +x: String, +db: R.CypherDatabase, +p: S.Row(), +rows: RowsR(), +acc: RowsR(), r: ER()) -> Type:
  match r:
    case R.eval_ok{out}:
      Sigma<&1, &1, RowsR(), +o => Q.UnwindRows(e, x, db, p, rows, o) & {out == List.reverse.go(&2, S.Row(), acc, o) : RowsR()}>
    case R.eval_error{err}:
      Sigma<&1, &1, S.Row(), +u => S.In(S.Row(), u, rows) & Q.Fails(Q.said(e, db, u, p), R.error_category(err))>

def unw_after(+e: A.CypherExpr, +x: String, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +rest: RowsR(), +acc: RowsR(), +us: RowsR(), r: ER(), hu: Q.UnwindOf(Q.said(e, db, u, p), x, u, us), ih: UnwRes(e, x, db, p, rest, List.reverse.go(&2, S.Row(), us, acc), r)) -> UnwRes(e, x, db, p, u <> rest, acc, r):
  match r:
    case R.eval_ok{+out}:
      match ih:
        case (+o2, (h2, +eq)):
          (List.append(&2, S.Row(), us, o2), ((us, (o2, (hu, (h2, {==})))), Equal.trans(RowsR(), out, List.reverse.go(&2, S.Row(), List.reverse.go(&2, S.Row(), us, acc), o2), List.reverse.go(&2, S.Row(), acc, List.append(&2, S.Row(), us, o2)), eq, rev_rev(us, acc, o2))))
    case R.eval_error{+err}:
      match ih:
        case (+u2, (hin, hf)):
          (u2, (Inr{hin}, hf))

def unw_ok(+e: A.CypherExpr, +x: String, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +rest: RowsR(), +acc: RowsR(), +v: A.CypherValue, hr: O.Right(Q.said(e, db, u, p), R.eval_ok{v}), vr: Sigma<&1, &1, RowsR(), +us => {QE.unwind_value_rows(x, v, u) == R.eval_ok{us} : ER()} & Q.Unwound(x, v, u, us)>, ih: @+acc2: RowsR() -> UnwRes(e, x, db, p, rest, acc2, GOU(e, x, rest, db, p, acc2))) -> UnwRes(e, x, db, p, u <> rest, acc, R.eval_bind(RowsR(), RowsR(), QE.unwind_value_rows(x, v, u), unwound => GOU(e, x, rest, db, p, List.reverse.go(&2, S.Row(), unwound, acc)))):
  match vr:
    case (+us, (+heq, hw)):
      %Equal.sym(ER(), QE.unwind_value_rows(x, v, u), R.eval_ok{us}, heq) : UnwRes(e, x, db, p, u <> rest, acc, R.eval_bind(RowsR(), RowsR(), _, unwound => GOU(e, x, rest, db, p, List.reverse.go(&2, S.Row(), unwound, acc))))
      unw_after(e, x, db, p, u, rest, acc, us, GOU(e, x, rest, db, p, List.reverse.go(&2, S.Row(), us, acc)), unwind_of(Q.said(e, db, u, p), x, v, u, us, hr, hw), ih(List.reverse.go(&2, S.Row(), us, acc)))

def unw_cons(+e: A.CypherExpr, +x: String, +db: R.CypherDatabase, +p: S.Row(), +u: S.Row(), +rest: RowsR(), +acc: RowsR(), r0: EV(), hr: O.Right(Q.said(e, db, u, p), r0), ih: @+acc2: RowsR() -> UnwRes(e, x, db, p, rest, acc2, GOU(e, x, rest, db, p, acc2))) -> UnwRes(e, x, db, p, u <> rest, acc, R.eval_bind(A.CypherValue, RowsR(), r0, value => R.eval_bind(RowsR(), RowsR(), QE.unwind_value_rows(x, value, u), unwound => GOU(e, x, rest, db, p, List.reverse.go(&2, S.Row(), unwound, acc))))):
  match r0:
    case R.eval_error{+err}:
      (u, (Inl{{==}}, fails_of(Q.said(e, db, u, p), err, hr)))
    case R.eval_ok{+v}:
      unw_ok(e, x, db, p, u, rest, acc, v, hr, vrows(x, v, u), ih)

def unw(+e: A.CypherExpr, +x: String, rows: RowsR(), +db: R.CypherDatabase, +p: S.Row(), +acc: RowsR()) -> UnwRes(e, x, db, p, rows, acc, GOU(e, x, rows, db, p, acc)):
  match rows:
    case Nil{}:
      (Nil{}, ({==}, {==}))
    case +u <> +rest:
      unw_cons(e, x, db, p, u, rest, acc, PX.eval_expression_with(~QE.subquery_hook_5, e, db, u, p), said_right(e, db, u, p), +acc2 => unw(e, x, rest, db, p, acc2))

def perm_to(+o: RowsR(), +out: RowsR(), eq: {out == o : RowsR()}) -> Q.Perm<S.Row(), o, out>:
  %Equal.sym(RowsR(), out, o, eq) : Q.Perm<S.Row(), o, _>
  perm_refl(S.Row(), o)

# --- The step -------------------------------------------------------------------------------------

def unwind_clause(+e: A.CypherExpr, +x: String, +db: R.CypherDatabase, +p: S.Row(), +rows: RowsR(), r: ER(), h: UnwRes(e, x, db, p, rows, Nil{}, r)) -> Q.UnwindClause(e, x, db, p, rows, RS.rows_step(db, r)):
  match r:
    case R.eval_ok{+out}:
      match h:
        case (+o, (ho, +eq)):
          ({==}, (o, (ho, perm_to(o, out, eq))))
    case R.eval_error{+err}:
      h

def unwind_step() -> RS.UnwindStep():
  pre => more => pr => db0 => +p => procs => scope => +db => +rows => +e => +x => nid => at => unwind_clause(e, x, db, p, rows, GOU(e, x, rows, db, p, Nil{}), unw(e, x, rows, db, p, Nil{}))
