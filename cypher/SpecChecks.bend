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
import ./Formal.bend as F
import ./FormalLaws.bend as L
import ./FormalPatternLaws.bend as PL
import ./FormalPatternProof.bend as PP
import ./Spec.bend as S
import ./SpecLaws.bend as SL
import ./SpecGiven.bend as Given
import ./SpecBase.bend as B
import ./SpecCases.bend as C
import ./SpecValues.bend as V

def EV() -> Data:
  R.CypherEval<A.CypherValue>

def yes() -> A.CypherValue:
  A.cypher_bool{True{}}

# --- The evaluator and the value the semantics gives ------------------------------------------
# From the laws of the expressions: every value the semantics defines is the
# evaluator's (FormalPatternLaws.value_sound, proved), and every value of the
# evaluator is the semantics', rand() apart (SpecLaws.value_complete).

def eval_is.go(holds: Bool, rewrite: Unit -> R.CypherEval<Maybe<&2, A.CypherExpr>>, +e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), h: {holds == False{} : Bool}) -> {PX.subst_value(PX.subst_when(holds, rewrite), Some{e}, PX.subst_context{db, u, p}) == E.eval(e, db, u, p) : EV()}:
  match holds:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({PX.subst_value(rewrite(Unit{}), Some{e}, PX.subst_context{db, u, p}) == E.eval(e, db, u, p) : EV()}, B.no2(h))

def eval_is(+e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), h: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}) -> {PX.eval_expression(e, db, u, p) == E.eval(e, db, u, p) : EV()}:
  eval_is.go(PX.has_pattern(e), _ => PX.subst_go(~PX.no_subquery_hook, Some{e}, 1n, Nil{}, Some{e}, PX.subst_walk{Nil{}}, PX.subst_context{db, u, p}), e, db, u, p, h)

def value_eval(+e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), +v: A.CypherValue, +h: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, g: {F.value(e, db, u, p) == Some{v} : V.MV()}) -> {E.eval(e, db, u, p) == R.eval_ok{v} : EV()}:
  %eval_is(e, db, u, p, h) : {_ == R.eval_ok{v} : EV()}
  %g : {PX.eval_expression(e, db, u, p) == L.defined_as(_, PX.eval_expression(e, db, u, p)) : EV()}
  PL.value_sound(~PX.no_subquery_hook, e, db, u, p)

def eval_value(+e: A.CypherExpr, +db: R.CypherDatabase, +u: S.Row(), +p: S.Row(), +v: A.CypherValue, +h: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, +hr: {S.random(Some{e}) == False{} : Bool}, g: {E.eval(e, db, u, p) == R.eval_ok{v} : EV()}) -> {F.value(e, db, u, p) == Some{v} : V.MV()}:
  SL.value_complete(e, db, u, p, v, hr, Equal.trans(EV(), PX.eval_expression(e, db, u, p), E.eval(e, db, u, p), R.eval_ok{v}, eval_is(e, db, u, p, h), g))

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
def full_get(+a: String, +u: S.Row(), +v: S.Row(), +s: B.Agree(S.dom(u), u, v), +d: {S.labels_in(S.dom(v), S.dom(u)) == True{} : Bool}, c: B.Alt<{S.has_label(a, S.dom(u)) == True{} : Bool}, {S.has_label(a, S.dom(u)) == False{} : Bool}>) -> {F.record_get(a, u) == F.record_get(a, v) : V.MV()}:
  match c:
    case B.inl{t}:
      B.agree_at(a, S.dom(u), u, v, s, t)
    case B.inr{+f}:
      Equal.trans(V.MV(), F.record_get(a, u), None{}, F.record_get(a, v), B.dom_none(a, u, f), Equal.sym(V.MV(), F.record_get(a, v), None{}, B.dom_none(a, v, B.contra(S.has_label(a, S.dom(v)), S.has_label(a, S.dom(u)), t => B.has_sub(a, S.dom(v), S.dom(u), t, d), f))))

def full_reads(m: Maybe<&2, A.CypherExpr>, +u: S.Row(), +v: S.Row(), +s: B.Agree(S.dom(u), u, v), +d: {S.labels_in(S.dom(v), S.dom(u)) == True{} : Bool}) -> V.Reads(m, u, v):
  match m:
    case None{}:
      Unit{}
    case Some{e}:
      match e:
        case A.expr_variable{+a}:
          full_get(a, u, v, s, d, B.two(S.has_label(a, S.dom(u))))
        case A.expr_property{base, _}:
          full_reads(Some{base}, u, v, s, d)
        case A.expr_label_test{base, _}:
          full_reads(Some{base}, u, v, s, d)
        case A.expr_index{x, y}:
          B.both{full_reads(Some{x}, u, v, s, d), full_reads(Some{y}, u, v, s, d)}
        case A.expr_slice{base, start, stop, by}:
          B.both{full_reads(Some{base}, u, v, s, d), B.both{full_reads(start, u, v, s, d), B.both{full_reads(stop, u, v, s, d), full_reads(by, u, v, s, d)}}}
        case A.expr_unary{_, arg}:
          full_reads(Some{arg}, u, v, s, d)
        case A.expr_binary{_, x, y}:
          B.both{full_reads(Some{x}, u, v, s, d), full_reads(Some{y}, u, v, s, d)}
        case A.expr_function{_, Nil{}, _}:
          Unit{}
        case A.expr_function{name, x <> rest, distinct}:
          B.both{full_reads(Some{x}, u, v, s, d), full_reads(Some{A.expr_function{name, rest, distinct}}, u, v, s, d)}
        case A.expr_case{input, Nil{}, fallback}:
          B.both{full_reads(input, u, v, s, d), full_reads(fallback, u, v, s, d)}
        case A.expr_case{input, A.cypher_case_branch{value, when, then} <> rest, fallback}:
          B.both{full_reads(value, u, v, s, d), B.both{full_reads(Some{when}, u, v, s, d), B.both{full_reads(Some{then}, u, v, s, d), full_reads(Some{A.expr_case{input, rest, fallback}}, u, v, s, d)}}}
        case A.expr_list{Nil{}}:
          Unit{}
        case A.expr_list{x <> rest}:
          B.both{full_reads(Some{x}, u, v, s, d), full_reads(Some{A.expr_list{rest}}, u, v, s, d)}
        case A.expr_map{Nil{}}:
          Unit{}
        case A.expr_map{A.cypher_map_entry_expr{_, x} <> rest}:
          B.both{full_reads(Some{x}, u, v, s, d), full_reads(Some{A.expr_map{rest}}, u, v, s, d)}
        case A.expr_list_comprehension{_, _, _, _}:
          Unit{}
        case A.expr_pattern{_}:
          Unit{}
        case A.expr_count_star{}:
          Unit{}
        case A.expr_star{}:
          Unit{}
        case A.expr_all{}:
          Unit{}
        case A.expr_quantifier{_, _, _, _}:
          Unit{}
        case A.expr_exists{_}:
          Unit{}
        case A.expr_exists_subquery{_}:
          Unit{}
        case A.expr_count_subquery{_}:
          Unit{}
        case A.expr_pattern_comprehension{_, _, _, _}:
          Unit{}
        case A.expr_reduce{_, _, _, _, _}:
          Unit{}
        case A.expr_literal{_}:
          Unit{}
        case A.expr_parameter{_}:
          Unit{}

# --- One condition -------------------------------------------------------------------------------------------

# the conditions hold no pattern and call no rand()
def Plain(c: PE.CypherPatternCheck) -> Data:
  match c:
    case PE.pattern_check{_, +e}:
      B.And<{PE.maybe_has_pattern(Some{e}) == False{} : Bool}, {S.random(Some{e}) == False{} : Bool}>

def Plains(cs: List<&2, PE.CypherPatternCheck>) -> Data:
  match cs:
    case Nil{}:
      Unit
    case c <> rest:
      B.And<Plain(c), Plains(rest)>

# the conditions are true in the row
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

# the same binding put over two rows
def agree_over.at(+k: String, +a: String, +w: A.CypherValue, +u: S.Row(), +v: S.Row(), c: Bool, hc: {String.eq(k, a) == c : Bool}, e: {F.record_get(k, u) == F.record_get(k, v) : V.MV()}) -> {Bool.pick(V.MV(), c, Some{w}, F.record_get(k, u)) == Bool.pick(V.MV(), c, Some{w}, F.record_get(k, v)) : V.MV()}:
  match c:
    case True{}:
      {==}
    case False{}:
      e

def agree_over(ks: List<&2, String>, +a: String, +w: A.CypherValue, +u: S.Row(), +v: S.Row(), h: B.Agree(ks, u, v)) -> B.Agree(ks, R.cypher_binding{a, w} <> u, R.cypher_binding{a, w} <> v):
  match ks h:
    case Nil{} _:
      Unit{}
    case +k <> rest B.both{e, m}:
      B.both{agree_over.at(k, a, w, u, v, String.eq(k, a), {==}, e), agree_over(rest, a, w, u, v, m)}

def over_head(+a: String, +w: A.CypherValue, +u: S.Row(), +v: S.Row()) -> {F.record_get(a, R.cypher_binding{a, w} <> u) == F.record_get(a, R.cypher_binding{a, w} <> v) : V.MV()}:
  %Equal.sym(Bool, String.eq(a, a), True{}, B.str_refl(a)) : {Bool.pick(V.MV(), _, Some{w}, F.record_get(a, u)) == Bool.pick(V.MV(), _, Some{w}, F.record_get(a, v)) : V.MV()}
  {==}

def over_agree(over: Maybe<&2, R.CypherBinding>, +u: S.Row(), +v: S.Row(), h: B.Agree(S.dom(u), u, v)) -> B.Agree(S.dom(PE.check_row(over, u)), PE.check_row(over, u), PE.check_row(over, v)):
  match over:
    case None{}:
      h
    case Some{R.cypher_binding{+a, +w}}:
      B.both{over_head(a, w, u, v), agree_over(S.dom(u), a, w, u, v, h)}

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

def tested.go(+over: Maybe<&2, R.CypherBinding>, +e: A.CypherExpr, +complete: Bool, +u: S.Row(), +r: S.Row(), +s: B.Agree(S.dom(u), u, r), w: B.Alt<{complete == False{} : Bool}, {S.labels_in(S.dom(r), S.dom(u)) == True{} : Bool}>, h: B.Alt<{complete == True{} : Bool}, {PE.check_ready(e, PE.check_row(over, u)) == True{} : Bool}>) -> V.Reads(Some{e}, PE.check_row(over, u), PE.check_row(over, r)):
  match w h:
    case _ B.inr{+t}:
      ready_reads(e, PE.check_row(over, u), PE.check_row(over, r), over_agree(over, u, r, s), t)
    case B.inl{f} B.inl{t}:
      Empty.absurd(V.Reads(Some{e}, PE.check_row(over, u), PE.check_row(over, r)), B.clash(complete, t, f))
    case B.inr{+d} B.inl{_}:
      full_reads(Some{e}, PE.check_row(over, u), PE.check_row(over, r), over_agree(over, u, r, s), over_dom(over, u, r, d))

# the value of a condition that is tested is the same in the row it grows to
def tested(+over: Maybe<&2, R.CypherBinding>, +e: A.CypherExpr, +complete: Bool, +u: S.Row(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +h: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, +g: Grows(complete, u, r), t: {Bool.or(complete, PE.check_ready(e, PE.check_row(over, u))) == True{} : Bool}) -> {F.value(e, db, PE.check_row(over, u), p) == F.value(e, db, PE.check_row(over, r), p) : V.MV()}:
  V.frame(Some{e}, False{}, db, PE.check_row(over, u), PE.check_row(over, r), p, h, tested.go(over, e, complete, u, r, B.fst(B.Agree(S.dom(u), u, r), B.Alt<{complete == False{} : Bool}, {S.labels_in(S.dom(r), S.dom(u)) == True{} : Bool}>, g), B.snd(B.Agree(S.dom(u), u, r), B.Alt<{complete == False{} : Bool}, {S.labels_in(S.dom(r), S.dom(u)) == True{} : Bool}>, g), B.or_e(complete, PE.check_ready(e, PE.check_row(over, u)), t)))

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

def found_true.go(+over: Maybe<&2, R.CypherBinding>, +e: A.CypherExpr, +complete: Bool, +u: S.Row(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +hp: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, hr: {S.random(Some{e}) == False{} : Bool}, +g: Grows(complete, u, r), h: B.And<{Bool.or(complete, PE.check_ready(e, PE.check_row(over, u))) == True{} : Bool}, {E.eval(e, db, PE.check_row(over, u), p) == R.eval_ok{yes()} : EV()}>) -> {F.value(e, db, PE.check_row(over, r), p) == Some{yes()} : V.MV()}:
  match h:
    case B.both{t, v}:
      %tested(over, e, complete, u, r, db, p, hp, g, t) : {_ == Some{yes()} : V.MV()}
      eval_value(e, db, PE.check_row(over, u), p, yes(), hp, hr, v)

# a condition found true is true in every row the row grows to
def found_true(c: PE.CypherPatternCheck, +complete: Bool, +u: S.Row(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), pl: Plain(c), +g: Grows(complete, u, r), h: {PE.check_at(c, complete, u, db, p) == R.eval_ok{PE.verdict_true{}} : VD()}) -> Holds(c, db, r, p):
  match c pl:
    case PE.pattern_check{+over, +e} B.both{+hp, hr}:
      found_true.go(over, e, complete, u, r, db, p, hp, hr, g, now_true(Bool.or(complete, PE.check_ready(e, PE.check_row(over, u))), e, db, PE.check_row(over, u), p, h))

def verdict_yes(+m: EV(), h: {m == R.eval_ok{yes()} : EV()}) -> {PE.check_verdict(m) == R.eval_ok{PE.verdict_true{}} : VD()}:
  Equal.cong(EV(), VD(), x => PE.check_verdict(x), m, R.eval_ok{yes()}, h)

def true_found.go(+over: Maybe<&2, R.CypherBinding>, +e: A.CypherExpr, +complete: Bool, +u: S.Row(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), +hp: {PE.maybe_has_pattern(Some{e}) == False{} : Bool}, +g: Grows(complete, u, r), t: {F.value(e, db, PE.check_row(over, r), p) == Some{yes()} : V.MV()}, ready: Bool, hr: {Bool.or(complete, PE.check_ready(e, PE.check_row(over, u))) == ready : Bool}) -> B.Alt<{PE.check_now(ready, e, db, PE.check_row(over, u), p) == R.eval_ok{PE.verdict_true{}} : VD()}, {PE.check_now(ready, e, db, PE.check_row(over, u), p) == R.eval_ok{PE.verdict_later{}} : VD()}>:
  match ready:
    case False{}:
      B.inr{{==}}
    case True{}:
      B.inl{verdict_yes(E.eval(e, db, PE.check_row(over, u), p), value_eval(e, db, PE.check_row(over, u), p, yes(), hp, Equal.trans(V.MV(), F.value(e, db, PE.check_row(over, u), p), F.value(e, db, PE.check_row(over, r), p), Some{yes()}, tested(over, e, complete, u, r, db, p, hp, g, hr), t)))}

# a condition true in a row it grows to is found true, or left for later
def true_found(c: PE.CypherPatternCheck, +complete: Bool, +u: S.Row(), +r: S.Row(), +db: R.CypherDatabase, +p: S.Row(), pl: Plain(c), +g: Grows(complete, u, r), t: Holds(c, db, r, p)) -> B.Alt<{PE.check_at(c, complete, u, db, p) == R.eval_ok{PE.verdict_true{}} : VD()}, {PE.check_at(c, complete, u, db, p) == R.eval_ok{PE.verdict_later{}} : VD()}>:
  match c pl:
    case PE.pattern_check{+over, +e} B.both{+hp, hr}:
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

def keep_row.nil(+u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, +h: {R.eval_ok{Some{PE.row_so_far{u, late}}} == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}, hl: Plains(late)) -> B.And<{u == u2 : S.Row()}, Plains(late2)>:
  %late_same(u, late, u2, late2, h) : B.And<{u == u2 : S.Row()}, Plains(_)>
  B.both{Equal.cong(RS(), S.Row(), x => row_of(x, u), R.eval_ok{Some{PE.row_so_far{u, late}}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h), hl}

# where checks_pass keeps the row, it is the same row; the conditions left are
# of those given
def keep_row.go(+c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, vd: VD(), pl: Plain(c), hl: Plains(late), ih: @+lt: List<&2, PE.CypherPatternCheck> -> Plains(lt) -> {PE.checks_pass(rest, complete, u, lt, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()} -> B.And<{u == u2 : S.Row()}, Plains(late2)>, h: {PE.checks_next(vd, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> B.And<{u == u2 : S.Row()}, Plains(late2)>:
  match vd:
    case R.eval_error{e}:
      Empty.absurd(B.And<{u == u2 : S.Row()}, Plains(late2)>, B.no(Equal.cong(RS(), Bool, v => got(v), R.eval_error{e}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_false{}}:
      Empty.absurd(B.And<{u == u2 : S.Row()}, Plains(late2)>, B.no(Equal.cong(RS(), Bool, v => got(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_true{}}:
      ih(late, hl, h)
    case R.eval_ok{PE.verdict_later{}}:
      ih(c <> late, B.both{pl, hl}, h)

def keep_row(cs: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, pl: Plains(cs), hl: Plains(late), h: {PE.checks_pass(cs, complete, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> B.And<{u == u2 : S.Row()}, Plains(late2)>:
  match cs pl:
    case Nil{} _:
      keep_row.nil(u, late, u2, late2, h, hl)
    case +c <> +rest B.both{pc, pr}:
      keep_row.go(c, rest, complete, u, late, db, p, u2, late2, PE.check_at(c, complete, u, db, p), pc, hl, +lt => a => b => keep_row(rest, complete, u, lt, db, p, u2, late2, pr, a, b), h)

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
def keep_true.go(+c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, +r: S.Row(), +pl: Plain(c), +g: Grows(complete, u, r), vd: VD(), hv: {PE.check_at(c, complete, u, db, p) == vd : VD()}, ih: @+lt: List<&2, PE.CypherPatternCheck> -> {PE.checks_pass(rest, complete, u, lt, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()} -> B.And<AllHold(lt, db, r, p), AllHold(rest, db, r, p)>, h: {PE.checks_next(vd, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> B.And<AllHold(late, db, r, p), AllHold(c <> rest, db, r, p)>:
  match vd:
    case R.eval_error{e}:
      Empty.absurd(B.And<AllHold(late, db, r, p), AllHold(c <> rest, db, r, p)>, B.no(Equal.cong(RS(), Bool, v => got(v), R.eval_error{e}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_false{}}:
      Empty.absurd(B.And<AllHold(late, db, r, p), AllHold(c <> rest, db, r, p)>, B.no(Equal.cong(RS(), Bool, v => got(v), R.eval_ok{None{}}, R.eval_ok{Some{PE.row_so_far{u2, late2}}}, h)))
    case R.eval_ok{PE.verdict_true{}}:
      keep_true.now(c, rest, late, r, db, p, found_true(c, complete, u, r, db, p, pl, g, hv), ih(late, h))
    case R.eval_ok{PE.verdict_later{}}:
      keep_true.later(c, rest, late, r, db, p, ih(c <> late, h))

def keep_true(cs: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +u2: S.Row(), +late2: List<&2, PE.CypherPatternCheck>, +r: S.Row(), pl: Plains(cs), +g: Grows(complete, u, r), +hl: AllHold(late2, db, r, p), h: {PE.checks_pass(cs, complete, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u2, late2}}} : RS()}) -> B.And<AllHold(late, db, r, p), AllHold(cs, db, r, p)>:
  match cs pl:
    case Nil{} _:
      keep_true.nil(u, late, u2, late2, r, db, p, h, hl)
    case +c <> +rest B.both{pc, +pr}:
      keep_true.go(c, rest, complete, u, late, db, p, u2, late2, r, pc, g, PE.check_at(c, complete, u, db, p), {==}, +lt => b => keep_true(rest, complete, u, lt, db, p, u2, late2, r, pr, g, hl, b), h)

# checks_pass keeps a row where the conditions are true in a row it grows to
type Passed<-cs: List<&2, PE.CypherPatternCheck>, -complete: Bool, -u: S.Row(), -late: List<&2, PE.CypherPatternCheck>, -db: R.CypherDatabase, -p: S.Row(), -r: S.Row()> is Data:
  passed{late2: List<&2, PE.CypherPatternCheck>, eq: {PE.checks_pass(cs, complete, u, late, db, p) == R.eval_ok{Some{PE.row_so_far{u, late2}}} : RS()}, plain: Plains(late2), hold: AllHold(late2, db, r, p)}

def keep.next(+c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +late1: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +vd: PE.CypherVerdict, hv: {PE.check_at(c, complete, u, db, p) == R.eval_ok{vd} : VD()}, hn: {PE.checks_next(R.eval_ok{vd}, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == PE.checks_pass(rest, complete, u, late1, db, p) : RS()}) -> {PE.checks_next(PE.check_at(c, complete, u, db, p), c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == PE.checks_pass(rest, complete, u, late1, db, p) : RS()}:
  %Equal.sym(VD(), PE.check_at(c, complete, u, db, p), R.eval_ok{vd}, hv) : {PE.checks_next(_, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == PE.checks_pass(rest, complete, u, late1, db, p) : RS()}
  hn

def keep.step(+c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +late1: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), +vd: PE.CypherVerdict, hv: {PE.check_at(c, complete, u, db, p) == R.eval_ok{vd} : VD()}, hn: {PE.checks_next(R.eval_ok{vd}, c, late, w => PE.checks_pass(rest, complete, u, w, db, p)) == PE.checks_pass(rest, complete, u, late1, db, p) : RS()}, ih: Passed<rest, complete, u, late1, db, p, r>) -> Passed<c <> rest, complete, u, late, db, p, r>:
  match ih:
    case passed{late2, eq, plain, hold}:
      passed{
        late2,
        Equal.trans(RS(), PE.checks_next(PE.check_at(c, complete, u, db, p), c, late, w => PE.checks_pass(rest, complete, u, w, db, p)), PE.checks_pass(rest, complete, u, late1, db, p), R.eval_ok{Some{PE.row_so_far{u, late2}}}, keep.next(c, rest, complete, u, late, late1, db, p, vd, hv, hn), eq),
        plain,
        hold
      }

def keep.go(+c: PE.CypherPatternCheck, +rest: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), pc: Plain(c), hc: Holds(c, db, r, p), pl: Plains(late), hl: AllHold(late, db, r, p), v: B.Alt<{PE.check_at(c, complete, u, db, p) == R.eval_ok{PE.verdict_true{}} : VD()}, {PE.check_at(c, complete, u, db, p) == R.eval_ok{PE.verdict_later{}} : VD()}>, ih: @+lt: List<&2, PE.CypherPatternCheck> -> Plains(lt) -> AllHold(lt, db, r, p) -> Passed<rest, complete, u, lt, db, p, r>) -> Passed<c <> rest, complete, u, late, db, p, r>:
  match v:
    case B.inl{e}:
      keep.step(c, rest, complete, u, late, late, db, p, r, PE.verdict_true{}, e, {==}, ih(late, pl, hl))
    case B.inr{e}:
      keep.step(c, rest, complete, u, late, c <> late, db, p, r, PE.verdict_later{}, e, {==}, ih(c <> late, B.both{pc, pl}, B.both{hc, hl}))

def keep(cs: List<&2, PE.CypherPatternCheck>, +complete: Bool, +u: S.Row(), +late: List<&2, PE.CypherPatternCheck>, +db: R.CypherDatabase, +p: S.Row(), +r: S.Row(), pcs: Plains(cs), pl: Plains(late), +g: Grows(complete, u, r), hcs: AllHold(cs, db, r, p), hl: AllHold(late, db, r, p)) -> Passed<cs, complete, u, late, db, p, r>:
  match cs pcs hcs:
    case Nil{} _ _:
      passed{late, {==}, pl, hl}
    case +c <> +rest B.both{+pc, +pr} B.both{+hc, +hr}:
      keep.go(c, rest, complete, u, late, db, p, r, pc, hc, pl, hl, true_found(c, complete, u, r, db, p, pc, g, hc), +lt => a => b => keep(rest, complete, u, lt, db, p, r, pr, a, g, hr, b))
