# The conditions of a pattern (its property maps and inline WHEREs) as the
# matcher tests them against what Spec.bend asks: checks_pass keeps a row only
# with the conditions true in every row it grows to, or left for later, and
# keeps every row in which they can be true.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./PatternEval.bend as PE
import ./PatternExprEval.bend as PX
import ./Outcome.bend as O
import ./Formal.bend as F
import ./FormalProof.bend as FP
import ./Spec.bend as S
import ./SpecTests.bend as SL
import ./SpecBase.bend as B
import ./SpecCases.bend as C
import ./SpecValues.bend as V

def EV() -> Data:
  R.CypherEval<A.CypherValue>

def yes() -> A.CypherValue:
  A.cypher_bool{True{}}

def IL() -> Data:
  List<&2, PE.CypherMatchItem>

# --- The evaluator and the semantics ---------------------------------------------------------------
# The matcher tests a condition by ExprEval.eval, which knows no patterns; its
# answer is what the semantics gives with no pattern answered
# (FormalLaws.right_plain, FormalProof.right_go). A condition holds no pattern,
# so that is what the semantics gives with the matcher's answers
# (Formal.meaning_here, SpecValues.frame).

def plain_right(+e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row()) -> O.Right(F.meaning(~E.no_rows, e, db, u, p), E.eval(e, db, u, p)):
  FP.right_go(~E.no_rows, Some{e}, 1n, Nil{}, A.cypher_null{}, E.eval_expr{}, db, u, p)

# --- The variables a condition reads -----------------------------------------------------------------------

def bound_is(m: V.MV(), +a: String, +u: S.Row(), hm: {F.record_get(a, u) == m : V.MV()}, h: {PE.is_bound(m) == True{} : Bool}) -> {S.has_label(a, S.dom(u)) == True{} : Bool}:
  match m:
    case None{}:
      Empty.absurd({S.has_label(a, S.dom(u)) == True{} : Bool}, B.no(h))
    case Some{+v}:
      B.dom_some(a, u, v, hm)

# the variables of a ready expression are the row's, so they keep their values
# in a row that agrees with it
def ready_reads(e: A.CypherExpr, +u: S.Row(), +v: S.Row(), +s: B.Agree(S.dom(u), u, v), +h: {PE.check_ready(e, u) == True{} : Bool}) -> V.Reads(Some{e}, u, v):
  match e:
    case A.expr_variable{+a}:
      B.agree_at(a, S.dom(u), u, v, s, bound_is(R.env_get(a, u), a, u, Equal.sym(V.MV(), R.env_get(a, u), F.record_get(a, u), B.get_is(a, u)), h))
    case A.expr_property{+base, _}:
      ready_reads(base, u, v, s, h)
    case A.expr_label_test{+base, _}:
      ready_reads(base, u, v, s, h)
    case A.expr_index{+x, +y}:
      B.both{ready_reads(x, u, v, s, B.and_l(PE.check_ready(x, u), PE.check_ready(y, u), h)), ready_reads(y, u, v, s, B.and_r(PE.check_ready(x, u), PE.check_ready(y, u), h))}
    case A.expr_unary{_, +arg}:
      ready_reads(arg, u, v, s, h)
    case A.expr_binary{_, +x, +y}:
      B.both{ready_reads(x, u, v, s, B.and_l(PE.check_ready(x, u), PE.check_ready(y, u), h)), ready_reads(y, u, v, s, B.and_r(PE.check_ready(x, u), PE.check_ready(y, u), h))}
    case A.expr_function{_, Nil{}, _}:
      Unit{}
    case A.expr_function{+name, +x <> +rest, +d}:
      B.both{ready_reads(x, u, v, s, B.and_l(PE.check_ready(x, u), PE.check_ready(A.expr_function{name, rest, d}, u), h)), ready_reads(A.expr_function{name, rest, d}, u, v, s, B.and_r(PE.check_ready(x, u), PE.check_ready(A.expr_function{name, rest, d}, u), h))}
    case A.expr_list{Nil{}}:
      Unit{}
    case A.expr_list{+x <> +rest}:
      B.both{ready_reads(x, u, v, s, B.and_l(PE.check_ready(x, u), PE.check_ready(A.expr_list{rest}, u), h)), ready_reads(A.expr_list{rest}, u, v, s, B.and_r(PE.check_ready(x, u), PE.check_ready(A.expr_list{rest}, u), h))}
    case A.expr_literal{_}:
      Unit{}
    case A.expr_parameter{_}:
      Unit{}
    case A.expr_slice{+a, +b, +c, +d}:
      Empty.absurd(V.Reads(Some{A.expr_slice{a, b, c, d}}, u, v), B.no(h))
    case A.expr_case{+a, +b, +c}:
      Empty.absurd(V.Reads(Some{A.expr_case{a, b, c}}, u, v), B.no(h))
    case A.expr_map{+a}:
      Empty.absurd(V.Reads(Some{A.expr_map{a}}, u, v), B.no(h))
    case A.expr_list_comprehension{+a, +b, +c, +d}:
      Empty.absurd(V.Reads(Some{A.expr_list_comprehension{a, b, c, d}}, u, v), B.no(h))
    case A.expr_pattern{+a}:
      Empty.absurd(V.Reads(Some{A.expr_pattern{a}}, u, v), B.no(h))
    case A.expr_count_star{}:
      Empty.absurd(V.Reads(Some{A.expr_count_star{}}, u, v), B.no(h))
    case A.expr_star{}:
      Empty.absurd(V.Reads(Some{A.expr_star{}}, u, v), B.no(h))
    case A.expr_all{}:
      Empty.absurd(V.Reads(Some{A.expr_all{}}, u, v), B.no(h))
    case A.expr_quantifier{+a, +b, +c, +d}:
      Empty.absurd(V.Reads(Some{A.expr_quantifier{a, b, c, d}}, u, v), B.no(h))
    case A.expr_exists{+a}:
      Empty.absurd(V.Reads(Some{A.expr_exists{a}}, u, v), B.no(h))
    case A.expr_exists_subquery{+a}:
      Empty.absurd(V.Reads(Some{A.expr_exists_subquery{a}}, u, v), B.no(h))
    case A.expr_count_subquery{+a}:
      Empty.absurd(V.Reads(Some{A.expr_count_subquery{a}}, u, v), B.no(h))
    case A.expr_pattern_comprehension{+a, +b, +c, +d}:
      Empty.absurd(V.Reads(Some{A.expr_pattern_comprehension{a, b, c, d}}, u, v), B.no(h))
    case A.expr_reduce{+a, +b, +c, +d, +k}:
      Empty.absurd(V.Reads(Some{A.expr_reduce{a, b, c, d, k}}, u, v), B.no(h))

# every variable has the same value in two rows with the same names, of which
# one agrees with the other
# --- One condition -------------------------------------------------------------------------------------------

# the condition holds no pattern, and is a test of a node or a relationship
# pattern of the items its
def Plain(c: PE.CypherPatternCheck, +its: IL()) -> Data:
  match c:
    case PE.pattern_check{+over, +e}:
      B.And<{PE.maybe_has_pattern(Some{e}) == False{} : Bool}, SL.Tested<PE.pattern_check{over, e}, its>>

def Plains(cs: List<&2, PE.CypherPatternCheck>, +its: IL()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case c <> rest:
      B.And<Plain(c, its), Plains(rest, its)>

# the conditions are true in the row
# the conditions hold no pattern
def NoPats(cs: List<&2, PE.CypherPatternCheck>) -> Data:
  match cs:
    case Nil{}:
      Unit
    case PE.pattern_check{_, +e} <> rest:
      B.And<{PE.maybe_has_pattern(Some{e}) == False{} : Bool}, NoPats(rest)>

def Holds(c: PE.CypherPatternCheck, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  match c:
    case PE.pattern_check{over, e}:
      {F.value(e, db, PE.check_row(over, r), p) == Some{yes()} : V.MV()}

def AllHold(cs: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  match cs:
    case Nil{}:
      Unit
    case c <> rest:
      B.And<Holds(c, db, r, p), AllHold(rest, db, r, p)>

def over_agree(over: Maybe<&2, R.CypherBinding>, +u: S.Row(), +v: S.Row(), h: B.Agree(S.dom(u), u, v)) -> B.Agree(S.dom(PE.check_row(over, u)), PE.check_row(over, u), PE.check_row(over, v)):
  match over:
    case None{}:
      h
    case Some{R.cypher_binding{+a, +w}}:
      B.both{V.over_head(a, w, u, v), V.agree_over(S.dom(u), a, w, u, v, h)}

def over_dom(over: Maybe<&2, R.CypherBinding>, +u: S.Row(), +v: S.Row(), h: {S.labels_in(S.dom(v), S.dom(u)) == True{} : Bool}) -> {S.labels_in(S.dom(PE.check_row(over, v)), S.dom(PE.check_row(over, u))) == True{} : Bool}:
  match over:
    case None{}:
      h
    case Some{R.cypher_binding{+a, +w}}:
      B.and_i(S.has_label(a, a <> S.dom(u)), S.labels_in(S.dom(v), a <> S.dom(u)), B.or_l(String.eq(a, a), S.has_label(a, S.dom(u)), B.str_refl(a)), B.all_tail(S.dom(v), a, S.dom(u), h))

# A row u that r agrees with, where a condition may be tested: it has the
# condition's variables, or else all that r has
def Grows(+complete: Bool, +u: S.Row(), +r: S.Row()) -> Data:
  B.And<B.Agree(S.dom(u), u, r), B.Alt<{complete == False{} : Bool}, {S.labels_in(S.dom(r), S.dom(u)) == True{} : Bool}>>

def tested.go(
  ~a1: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  ~a2: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  +over: Maybe<&2, R.CypherBinding>, +e: A.CypherExpr, +complete: Bool, +u: S.Row(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +hp: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, +s: B.Agree(S.dom(u), u, r), w: B.Alt<{complete == False{} : Bool}, {S.labels_in(S.dom(r), S.dom(u)) == True{} : Bool}>, h: B.Alt<{complete == True{} : Bool}, {PE.check_ready(e, PE.check_row(over, u)) == True{} : Bool}>
) -> {F.meaning(~a1, e, db, PE.check_row(over, u), p) == F.meaning(~a2, e, db, PE.check_row(over, r), p) : O.Outcome}:
  match w h:
    case _ B.inr{+t}:
      V.frame_ready(~a1, ~a2, Some{e}, 1n, db, PE.check_row(over, u), PE.check_row(over, r), p, hp, ready_reads(e, PE.check_row(over, u), PE.check_row(over, r), over_agree(over, u, r, s), t))
    case B.inl{f} B.inl{t}:
      Empty.absurd({F.meaning(~a1, e, db, PE.check_row(over, u), p) == F.meaning(~a2, e, db, PE.check_row(over, r), p) : O.Outcome}, B.clash(complete, t, f))
    case B.inr{+d} B.inl{_}:
      V.frame(~a1, ~a2, Some{e}, 1n, Nil{}, "", A.cypher_null{}, db, PE.check_row(over, u), PE.check_row(over, r), p, hp, B.both{over_agree(over, u, r, s), over_dom(over, u, r, d)})

# the meaning of a condition that is tested is the same in the row it grows to
def tested(
  ~a1: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  ~a2: R.CypherDatabase -> List<&2, R.CypherBinding> -> E.CypherAsk -> List<&2, R.CypherBinding> -> R.CypherEval<List<&2, List<&2, R.CypherBinding>>>,
  +over: Maybe<&2, R.CypherBinding>, +e: A.CypherExpr, +complete: Bool, +u: S.Row(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +h: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, +g: Grows(complete, u, r), t: {Bool.or(complete, PE.check_ready(e, PE.check_row(over, u))) == True{} : Bool}
) -> {F.meaning(~a1, e, db, PE.check_row(over, u), p) == F.meaning(~a2, e, db, PE.check_row(over, r), p) : O.Outcome}:
  tested.go(~a1, ~a2, over, e, complete, u, r, db, p, h, B.fst(B.Agree(S.dom(u), u, r), B.Alt<{complete == False{} : Bool}, {S.labels_in(S.dom(r), S.dom(u)) == True{} : Bool}>, g), B.snd(B.Agree(S.dom(u), u, r), B.Alt<{complete == False{} : Bool}, {S.labels_in(S.dom(r), S.dom(u)) == True{} : Bool}>, g), B.or_e(complete, PE.check_ready(e, PE.check_row(over, u)), t))


def VD() -> Data:
  R.CypherEval<PE.CypherVerdict>

def is_later(v: VD()) -> Bool:
  match v:
    case R.eval_ok{PE.verdict_later{}}:
      True{}
    case _:
      False{}

def now_true(ready: Bool, +e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), h: {PE.check_now(ready, e, db, u, p) == R.eval_ok{PE.verdict_true{}} : VD()}) -> B.And<{ready == True{} : Bool}, {E.eval(e, db, u, p) == R.eval_ok{yes()} : EV()}>:
  match ready:
    case True{}:
      B.both{{==}, C.verdict_true(E.eval(e, db, u, p), h)}
    case False{}:
      Empty.absurd(B.And<{False{} == True{} : Bool}, {E.eval(e, db, u, p) == R.eval_ok{yes()} : EV()}>, B.no2(Equal.cong(VD(), Bool, v => is_later(v), R.eval_ok{PE.verdict_later{}}, R.eval_ok{PE.verdict_true{}}, h)))
def OC() -> Data:
  O.Outcome


# where the evaluator finds a condition true and the semantics, with no pattern
# answered, gives it a meaning, the meaning is true
def true_at(+e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), d: {O.is_defined(F.meaning(~E.no_rows, e, db, u, p)) == True{} : Bool}, v: {E.eval(e, db, u, p) == R.eval_ok{yes()} : EV()}) -> {F.meaning(~E.no_rows, e, db, u, p) == O.gives{yes()} : OC()}:
  Equal.trans(OC(), F.meaning(~E.no_rows, e, db, u, p), O.told(E.eval(e, db, u, p)), O.gives{yes()},
    Equal.sym(OC(), O.told(E.eval(e, db, u, p)), F.meaning(~E.no_rows, e, db, u, p), FP.complete_of(F.meaning(~E.no_rows, e, db, u, p), E.eval(e, db, u, p), plain_right(e, db, u, p), d)),
    Equal.cong(EV(), OC(), x => O.told(x), E.eval(e, db, u, p), R.eval_ok{yes()}, v))

def found_true.go(~db: R.CypherDatabase, ~p: S.Row(), +over: Maybe<&2, R.CypherBinding>, +e: A.CypherExpr, +complete: Bool, +u: S.Row(), +r: S.Row(), +hp: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, +g: Grows(complete, u, r), dc: {O.is_defined(F.meaning_here(e, db, PE.check_row(over, r), p)) == True{} : Bool}, h: B.And<{Bool.or(complete, PE.check_ready(e, PE.check_row(over, u))) == True{} : Bool}, {E.eval(e, db, PE.check_row(over, u), p) == R.eval_ok{yes()} : EV()}>) -> {F.value(e, db, PE.check_row(over, r), p) == Some{yes()} : V.MV()}:
  match h:
    case B.both{+t, v}:
      +te = tested(~E.no_rows, ~(+d => +pp => a => +rr => PX.ask_rows(d, pp, a, rr, q => PX.no_subquery_hook(d, pp, q, rr))), over, e, complete, u, r, db, p, hp, g, t)
      Equal.cong(OC(), V.MV(), o => O.value_of(o), F.meaning_here(e, db, PE.check_row(over, r), p), O.gives{yes()},
        Equal.trans(OC(), F.meaning_here(e, db, PE.check_row(over, r), p), F.meaning(~E.no_rows, e, db, PE.check_row(over, u), p), O.gives{yes()},
          Equal.sym(OC(), F.meaning(~E.no_rows, e, db, PE.check_row(over, u), p), F.meaning_here(e, db, PE.check_row(over, r), p), te),
          true_at(e, db, PE.check_row(over, u), p, Equal.trans(Bool, O.is_defined(F.meaning(~E.no_rows, e, db, PE.check_row(over, u), p)), O.is_defined(F.meaning_here(e, db, PE.check_row(over, r), p)), True{}, Equal.cong(OC(), Bool, o => O.is_defined(o), F.meaning(~E.no_rows, e, db, PE.check_row(over, u), p), F.meaning_here(e, db, PE.check_row(over, r), p), te), dc), v)))

# a condition found true is true in every row the row grows to
def found_true(~its: IL(), ~db: R.CypherDatabase, ~p: S.Row(), c: PE.CypherPatternCheck, +complete: Bool, +u: S.Row(), +r: S.Row(), pl: Plain(c, its), +g: Grows(complete, u, r), dc: {O.is_defined(SL.test_meaning(c, db, r, p)) == True{} : Bool}, h: {PE.check_at(c, complete, u, db, p) == R.eval_ok{PE.verdict_true{}} : VD()}) -> Holds(c, db, r, p):
  match c pl:
    case PE.pattern_check{+over, +e} B.both{+hp, tc}:
      found_true.go(~db, ~p, over, e, complete, u, r, hp, g, dc, now_true(Bool.or(complete, PE.check_ready(e, PE.check_row(over, u))), e, db, PE.check_row(over, u), p, h))

def verdict_yes(+m: EV(), h: {m == R.eval_ok{yes()} : EV()}) -> {PE.check_verdict(m) == R.eval_ok{PE.verdict_true{}} : VD()}:
  Equal.cong(EV(), VD(), x => PE.check_verdict(x), m, R.eval_ok{yes()}, h)

# where the semantics gives true, so does the evaluator, with no pattern answered
def value_eval(+e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), g: {O.value_of(F.meaning(~E.no_rows, e, db, u, p)) == Some{yes()} : V.MV()}) -> {E.eval(e, db, u, p) == R.eval_ok{yes()} : EV()}:
  FP.sound_of(F.meaning(~E.no_rows, e, db, u, p), E.eval(e, db, u, p), plain_right(e, db, u, p), yes(), g)

def true_found.go(+over: Maybe<&2, R.CypherBinding>, +e: A.CypherExpr, +complete: Bool, +u: S.Row(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +hp: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, +g: Grows(complete, u, r), t: {F.value(e, db, PE.check_row(over, r), p) == Some{yes()} : V.MV()}, ready: Bool, hr: {Bool.or(complete, PE.check_ready(e, PE.check_row(over, u))) == ready : Bool}) -> B.Alt<{PE.check_now(ready, e, db, PE.check_row(over, u), p) == R.eval_ok{PE.verdict_true{}} : VD()}, {PE.check_now(ready, e, db, PE.check_row(over, u), p) == R.eval_ok{PE.verdict_later{}} : VD()}>:
  match ready:
    case False{}:
      B.inr{{==}}
    case True{}:
      B.inl{verdict_yes(E.eval(e, db, PE.check_row(over, u), p), value_eval(e, db, PE.check_row(over, u), p, Equal.trans(V.MV(), O.value_of(F.meaning(~E.no_rows, e, db, PE.check_row(over, u), p)), F.value(e, db, PE.check_row(over, r), p), Some{yes()}, Equal.cong(OC(), V.MV(), o => O.value_of(o), F.meaning(~E.no_rows, e, db, PE.check_row(over, u), p), F.meaning_here(e, db, PE.check_row(over, r), p), tested(~E.no_rows, ~(+d => +pp => a => +rr => PX.ask_rows(d, pp, a, rr, q => PX.no_subquery_hook(d, pp, q, rr))), over, e, complete, u, r, db, p, hp, g, hr)), t)))}

# a condition true in a row it grows to is found true, or left for later
def true_found(+its: IL(), c: PE.CypherPatternCheck, +complete: Bool, +u: S.Row(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), pl: Plain(c, its), +g: Grows(complete, u, r), t: Holds(c, db, r, p)) -> B.Alt<{PE.check_at(c, complete, u, db, p) == R.eval_ok{PE.verdict_true{}} : VD()}, {PE.check_at(c, complete, u, db, p) == R.eval_ok{PE.verdict_later{}} : VD()}>:
  match c pl:
    case PE.pattern_check{+over, +e} B.both{+hp, _}:
      true_found.go(over, e, complete, u, r, db, p, hp, g, t, Bool.or(complete, PE.check_ready(e, PE.check_row(over, u))), {==})

# --- The conditions of a node or a relationship ------------------------------------------------------------------

def RS() -> Data:
  R.CypherEval<Maybe<&2, PE.CypherRowSoFar>>

def got(r: RS()) -> Bool:
  match r:
    case R.eval_ok{Some{_}}:
      True{}
    case _:
      False{}

def row_of(r: RS(), d: S.Row()) -> S.Row():
  match r:
    case R.eval_ok{Some{PE.row_so_far{u, _}}}:
      u
    case _:
      d

def late_of(r: RS()) -> List<&2, PE.CypherPatternCheck>:
  match r:
    case R.eval_ok{Some{PE.row_so_far{_, late}}}:
      late
    case _:
      Nil{}

def late_same(+u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, h: {R.eval_ok{Some{PE.row_so_far{u, late}}} == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> {late == late2 : List<&2, PE.CypherPatternCheck>}:
  Equal.cong(RS(), List<&2, PE.CypherPatternCheck>, x => late_of(x), R.eval_ok{Some{PE.row_so_far{u, late}}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)

def keep_row.nil(+its: List<&2, PE.CypherMatchItem>, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, +h: {R.eval_ok{Some{PE.row_so_far{u, late}}} == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}, hl: Plains(late, its)) -> B.And<{u == u2 : S.Row()}, Plains(late2, its)>:
  %late_same(u, late, u2, late2, h) : B.And<{u == u2 : S.Row()}, Plains(_, its)>
  B.both{Equal.cong(RS(), S.Row(), x => row_of(x, u), R.eval_ok{Some{PE.row_so_far{u, late}}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h), hl}

# where checks_pass keeps the row, it is the same row; the conditions left are
# of those given
def keep_row.go(+its: List<&2, PE.CypherMatchItem>, +c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, vd: VD(), pl: Plain(c, its), hl: Plains(late, its), ih: @+lt: List<&2, PE.CypherPatternCheck> -> Plains(lt, its) -> {PE.checks_pass(rest, complete, u, lt, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()} -> B.And<{u == u2 : S.Row()}, Plains(late2, its)>, h: {PE.checks_next(vd, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> B.And<{u == u2 : S.Row()}, Plains(late2, its)>:
  match vd:
    case R.eval_error{e}:
      Empty.absurd(B.And<{u == u2 : S.Row()}, Plains(late2, its)>, B.no(Equal.cong(RS(), Bool, v => got(v), R.eval_error{e}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_false{}}:
      Empty.absurd(B.And<{u == u2 : S.Row()}, Plains(late2, its)>, B.no(Equal.cong(RS(), Bool, v => got(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_true{}}:
      ih(late, hl, h)
    case R.eval_ok{PE.verdict_later{}}:
      ih(c <> late, B.both{pl, hl}, h)

def keep_row(+its: List<&2, PE.CypherMatchItem>, cs: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, pl: Plains(cs, its), hl: Plains(late, its), h: {PE.checks_pass(cs, complete, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> B.And<{u == u2 : S.Row()}, Plains(late2, its)>:
  match cs pl:
    case Nil{} _:
      keep_row.nil(its, u, late, u2, late2, h, hl)
    case +c <> +rest B.both{pc, pr}:
      keep_row.go(its, c, rest, complete, u, late, db, p, u2, late2, PE.check_at(c, complete, u, db, p), pc, hl, +lt => a => b => keep_row(its, rest, complete, u, lt, db, p, u2, late2, pr, a, b), h)

def DL(+late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row()) -> Data:
  {SL.tests_defined(late, db, r, p) == True{} : Bool}

def keep_defs.nil(+u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +h: {R.eval_ok{Some{PE.row_so_far{u, late}}} == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}, dl: DL(late, db, r, p)) -> DL(late2, db, r, p):
  %late_same(u, late, u2, late2, h) : DL(_, db, r, p)
  dl

def keep_defs.go(+c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, vd: VD(), dc: {O.is_defined(SL.test_meaning(c, db, r, p)) == True{} : Bool}, dl: DL(late, db, r, p), ih: @+lt: List<&2, PE.CypherPatternCheck> -> DL(lt, db, r, p) -> {PE.checks_pass(rest, complete, u, lt, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()} -> DL(late2, db, r, p), h: {PE.checks_next(vd, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> DL(late2, db, r, p):
  match vd:
    case R.eval_error{e}:
      Empty.absurd(DL(late2, db, r, p), B.no(Equal.cong(RS(), Bool, v => got(v), R.eval_error{e}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_false{}}:
      Empty.absurd(DL(late2, db, r, p), B.no(Equal.cong(RS(), Bool, v => got(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_true{}}:
      ih(late, dl, h)
    case R.eval_ok{PE.verdict_later{}}:
      ih(c <> late, B.and_i(O.is_defined(SL.test_meaning(c, db, r, p)), SL.tests_defined(late, db, r, p), dc, dl), h)

# the conditions checks_pass leaves for later have a meaning in r, if those
# given and those left before have
def keep_defs(cs: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +r: S.Row(), +p: S.Row(), +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, +ds: DL(cs, db, r, p), dl: DL(late, db, r, p), h: {PE.checks_pass(cs, complete, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> DL(late2, db, r, p):
  match cs:
    case Nil{}:
      keep_defs.nil(u, late, u2, late2, db, r, p, h, dl)
    case +c <> +rest:
      keep_defs.go(c, rest, complete, u, late, db, r, p, u2, late2, PE.check_at(c, complete, u, db, p), B.and_l(O.is_defined(SL.test_meaning(c, db, r, p)), SL.tests_defined(rest, db, r, p), ds), dl, +lt => a => b => keep_defs(rest, complete, u, lt, db, r, p, u2, late2, B.and_r(O.is_defined(SL.test_meaning(c, db, r, p)), SL.tests_defined(rest, db, r, p), ds), a, b), h)

def keep_true.nil(+u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), h: {R.eval_ok{Some{PE.row_so_far{u, late}}} == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}, hl: AllHold(late2, db, r, p)) -> B.And<AllHold(late, db, r, p), Unit>:
  %Equal.sym(List<&2, PE.CypherPatternCheck>, late, late2, late_same(u, late, u2, late2, h)) : B.And<AllHold(_, db, r, p), Unit>
  B.both{hl, Unit{}}

def keep_true.now(-c: PE.CypherPatternCheck, -rest: List<&2, PE.CypherPatternCheck>, -late: List<&2, PE.CypherPatternCheck>, -r: S.Row(), -db: R.CypherDatabase, -p: S.Row(), hc: Holds(c, db, r, p), h: B.And<AllHold(late, db, r, p), AllHold(rest, db, r, p)>) -> B.And<AllHold(late, db, r, p), AllHold(c <> rest, db, r, p)>:
  match h:
    case B.both{a, b}:
      B.both{a, B.both{hc, b}}

def keep_true.later(-c: PE.CypherPatternCheck, -rest: List<&2, PE.CypherPatternCheck>, -late: List<&2, PE.CypherPatternCheck>, -r: S.Row(), -db: R.CypherDatabase, -p: S.Row(), h: B.And<AllHold(c <> late, db, r, p), AllHold(rest, db, r, p)>) -> B.And<AllHold(late, db, r, p), AllHold(c <> rest, db, r, p)>:
  match h:
    case B.both{B.both{hc, a}, b}:
      B.both{a, B.both{hc, b}}

# and all are true in a row it grows to, if those left are
def keep_true.go(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), +c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, +r: S.Row(), +pl: Plain(c, its), +g: Grows(complete, u, r), dc: {O.is_defined(SL.test_meaning(c, db, r, p)) == True{} : Bool}, vd: VD(), hv: {PE.check_at(c, complete, u, db, p) == vd : VD()}, ih: @+lt: List<&2, PE.CypherPatternCheck> -> {PE.checks_pass(rest, complete, u, lt, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()} -> B.And<AllHold(lt, db, r, p), AllHold(rest, db, r, p)>, h: {PE.checks_next(vd, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> B.And<AllHold(late, db, r, p), AllHold(c <> rest, db, r, p)>:
  match vd:
    case R.eval_error{e}:
      Empty.absurd(B.And<AllHold(late, db, r, p), AllHold(c <> rest, db, r, p)>, B.no(Equal.cong(RS(), Bool, v => got(v), R.eval_error{e}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_false{}}:
      Empty.absurd(B.And<AllHold(late, db, r, p), AllHold(c <> rest, db, r, p)>, B.no(Equal.cong(RS(), Bool, v => got(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_true{}}:
      keep_true.now(c, rest, late, r, db, p, found_true(~its, ~db, ~p, c, complete, u, r, pl, g, dc, hv), ih(late, h))
    case R.eval_ok{PE.verdict_later{}}:
      keep_true.later(c, rest, late, r, db, p, ih(c <> late, h))

def keep_true(~its: List<&2, PE.CypherMatchItem>, ~db: R.CypherDatabase, ~p: S.Row(), cs: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, +r: S.Row(), pl: Plains(cs, its), +g: Grows(complete, u, r), +hl: AllHold(late2, db, r, p), +ds: {SL.tests_defined(cs, db, r, p) == True{} : Bool}, h: {PE.checks_pass(cs, complete, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> B.And<AllHold(late, db, r, p), AllHold(cs, db, r, p)>:
  match cs pl:
    case Nil{} _:
      keep_true.nil(u, late, u2, late2, r, db, p, h, hl)
    case +c <> +rest B.both{pc, +pr}:
      keep_true.go(~its, ~db, ~p, c, rest, complete, u, late, u2, late2, r, pc, g, B.and_l(O.is_defined(SL.test_meaning(c, db, r, p)), SL.tests_defined(rest, db, r, p), ds), PE.check_at(c, complete, u, db, p), {==}, +lt => b => keep_true(~its, ~db, ~p, rest, complete, u, lt, u2, late2, r, pr, g, hl, B.and_r(O.is_defined(SL.test_meaning(c, db, r, p)), SL.tests_defined(rest, db, r, p), ds), b), h)

# checks_pass keeps a row where the conditions are true in a row it grows to
type Passed<-cs: List<&2, PE.CypherPatternCheck>, -complete: Bool, -u: S.Row(), -late: List<&2, PE.CypherPatternCheck>, -db: R.CypherDatabase, -p: S.Row(), -r: S.Row(), -its: List<&2, PE.CypherMatchItem>> is Data:
  passed{late2: List<&2, PE.CypherPatternCheck>, eq: {PE.checks_pass(cs, complete, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u, late2}}} : RS()}, plain: Plains(late2, its), hold: AllHold(late2, db, r, p)}

def keep.next(+c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +late1: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +vd: PE.CypherVerdict, hv: {PE.check_at(c, complete, u, db, p) == R.eval_ok{vd} : VD()}, hn: {PE.checks_next(R.eval_ok{vd}, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == PE.checks_pass(rest, complete, u, late1, db, p) : RS()}) -> {PE.checks_next(PE.check_at(c, complete, u, db, p), c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == PE.checks_pass(rest, complete, u, late1, db, p) : RS()}:
  %Equal.sym(VD(), PE.check_at(c, complete, u, db, p), R.eval_ok{vd}, hv) : {PE.checks_next(_, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == PE.checks_pass(rest, complete, u, late1, db, p) : RS()}
  hn

def keep.step(+its: List<&2, PE.CypherMatchItem>, +c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +late1: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +vd: PE.CypherVerdict, hv: {PE.check_at(c, complete, u, db, p) == R.eval_ok{vd} : VD()}, hn: {PE.checks_next(R.eval_ok{vd}, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == PE.checks_pass(rest, complete, u, late1, db, p) : RS()}, ih: Passed<rest, complete, u, late1, db, p, r, its>) -> Passed<c <> rest, complete, u, late, db, p, r, its>:
  match ih:
    case passed{late2, eq, plain, hold}:
      passed{
        late2,
        Equal.trans(RS(), PE.checks_next(PE.check_at(c, complete, u, db, p), c, late, w => PE.checks_pass(rest, complete, u, w, db, p)), PE.checks_pass(rest, complete, u, late1, db, p), R.eval_ok{Some{PE.row_so_far{u, late2}}}, keep.next(c, rest, complete, u, late, late1, db, p, vd, hv, hn), eq),
        plain,
        hold
      }

def keep.go(+its: List<&2, PE.CypherMatchItem>, +c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), pc: Plain(c, its), hc: Holds(c, db, r, p), pl: Plains(late, its), hl: AllHold(late, db, r, p), v: B.Alt<{PE.check_at(c, complete, u, db, p) == R.eval_ok{PE.verdict_true{}} : VD()}, {PE.check_at(c, complete, u, db, p) == R.eval_ok{PE.verdict_later{}} : VD()}>, ih: @+lt: List<&2, PE.CypherPatternCheck> -> Plains(lt, its) -> AllHold(lt, db, r, p) -> Passed<rest, complete, u, lt, db, p, r, its>) -> Passed<c <> rest, complete, u, late, db, p, r, its>:
  match v:
    case B.inl{e}:
      keep.step(its, c, rest, complete, u, late, late, db, p, r, PE.verdict_true{}, e, {==}, ih(late, pl, hl))
    case B.inr{e}:
      keep.step(its, c, rest, complete, u, late, c <> late, db, p, r, PE.verdict_later{}, e, {==}, ih(c <> late, B.both{pc, pl}, B.both{hc, hl}))

def keep(+its: List<&2, PE.CypherMatchItem>, cs: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), pcs: Plains(cs, its), pl: Plains(late, its), +g: Grows(complete, u, r), hcs: AllHold(cs, db, r, p), hl: AllHold(late, db, r, p)) -> Passed<cs, complete, u, late, db, p, r, its>:
  match cs pcs hcs:
    case Nil{} _ _:
      passed{late, {==}, pl, hl}
    case +c <> +rest B.both{+pc, +pr} B.both{+hc, +hr}:
      keep.go(its, c, rest, complete, u, late, db, p, r, pc, hc, pl, hl, true_found(its, c, complete, u, r, db, p, pc, g, hc), +lt => a => b => keep(its, rest, complete, u, lt, db, p, r, pr, a, g, hr, b))
