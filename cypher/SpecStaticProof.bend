# The proof of SpecStaticLaws.bend, written by tools/spec_static_proof_gen.py
# (which writes out the cases of patterns and the clashes of constructors).
#
# Soundness is a recursion on the expression, as the check's; completeness a
# recursion on the derivation.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Tokens.bend as T
import ./StaticTypes.bend as ST
import ./SpecStatic.bend as S
import ./Semantic.bend as SEM
import ./SpecStaticLaws.bend as L

# what the check answers
def Ans() -> Data:
  R.CypherEval<ST.SType>

# --- Accepted: the parts of an answer ------------------------------------------------------
# Each takes a composed answer that is ok apart: k is told that its parts are.

def is_ok(r: Ans()) -> Type:
  match r:
    case R.eval_ok{_}:
      Unit
    case R.eval_error{_}:
      Empty

def no_error(-P: Type, -e: R.CypherRuntimeError, -t: ST.SType, h: {R.eval_error{e} == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> P:
  Empty.absurd(P, (%Equal.sym(R.CypherEval<ST.SType>, R.eval_error{e}, R.eval_ok{t}, h) : is_ok(_); Unit{}))

def ok_type(r: Ans()) -> ST.SType:
  match r:
    case R.eval_ok{t}:
      t
    case R.eval_error{_}:
      ST.st_any{}

def ok_inj(-u: ST.SType, -t: ST.SType, h: {R.eval_ok{u} == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> {u == t : ST.SType}:
  Equal.cong(R.CypherEval<ST.SType>, ST.SType, r => ok_type(r), R.eval_ok{u}, R.eval_ok{t}, h)

def bind_k(r: Ans(), -f: ST.SType -> R.CypherEval<ST.SType>, -t: ST.SType, -P: Type, h: {SEM.sbind(r, f) == R.eval_ok{t} : R.CypherEval<ST.SType>}, k: @u: ST.SType -> @hr: {r == R.eval_ok{u} : R.CypherEval<ST.SType>} -> @hf: {f(u) == R.eval_ok{t} : R.CypherEval<ST.SType>} -> P) -> P:
  match r:
    case R.eval_error{e}:
      no_error(P, e, t, h)
    case R.eval_ok{u}:
      k(u, {==}, h)

def first_k(r: Ans(), -f: Ans(), -t: ST.SType, -P: Type, h: {SEM.sfirst(r, f) == R.eval_ok{t} : R.CypherEval<ST.SType>}, k: @u: ST.SType -> @hr: {r == R.eval_ok{u} : R.CypherEval<ST.SType>} -> @hf: {f == R.eval_ok{t} : R.CypherEval<ST.SType>} -> P) -> P:
  match r:
    case R.eval_error{e}:
      no_error(P, e, t, h)
    case R.eval_ok{u}:
      k(u, {==}, h)

# (the type of an ok answer, at hand)
def live_k(r: Ans(), -t: ST.SType, -P: Type, h: {r == R.eval_ok{t} : R.CypherEval<ST.SType>}, k: @u: ST.SType -> @hr: {r == R.eval_ok{u} : R.CypherEval<ST.SType>} -> @hu: {u == t : ST.SType} -> P) -> P:
  match r:
    case R.eval_error{e}:
      no_error(P, e, t, h)
    case R.eval_ok{u}:
      k(u, {==}, ok_inj(u, t, h))

def typed_k(m: Maybe<&2, ST.SType>, -e: R.CypherRuntimeError, -t: ST.SType, -P: Type, h: {SEM.typed(m, e) == R.eval_ok{t} : R.CypherEval<ST.SType>}, k: @hm: {m == Some{t} : Maybe<&2, ST.SType>} -> P) -> P:
  match m:
    case None{}:
      no_error(P, e, t, h)
    case Some{u}:
      k(Equal.cong(ST.SType, Maybe<&2, ST.SType>, x => Some{x}, u, t, ok_inj(u, t, h)))

def bool_k(b: Bool, -e: R.CypherRuntimeError, -t: ST.SType, -P: Type, h: {Bool.pick(R.CypherEval<ST.SType>, b, R.eval_ok{ST.st_bool{}}, R.eval_error{e}) == R.eval_ok{t} : R.CypherEval<ST.SType>}, k: @hb: {b == True{} : Bool} -> @ht: {ST.st_bool{} == t : ST.SType} -> P) -> P:
  match b:
    case True{}:
      k({==}, ok_inj(ST.st_bool{}, t, h))
    case False{}:
      no_error(P, e, t, h)

def test_k(r: Ans(), -t: ST.SType, -P: Type, h: {SEM.sx_test(r) == R.eval_ok{t} : R.CypherEval<ST.SType>}, k: @u: ST.SType -> @hr: {r == R.eval_ok{u} : R.CypherEval<ST.SType>} -> @hb: {ST.may_be_bool(u) == True{} : Bool} -> @ht: {ST.st_bool{} == t : ST.SType} -> P) -> P:
  match r:
    case R.eval_error{e}:
      no_error(P, e, t, h)
    case R.eval_ok{+u}:
      bool_k(ST.may_be_bool(u), SEM.serr("InvalidArgumentType"), t, P, h, hb => ht => k(u, {==}, hb, ht))

# --- What an accepted reading means --------------------------------------------------------

# an expression read for its truth: a value (its type is not yet known to be
# a Boolean's), or a pattern
def TestClaim(s: S.Scope(), a: ST.SAgg, e: A.CypherExpr, t: ST.SType) -> Type:
  Either<&1, &1, S.HasType(s, a, e, t), {ST.st_bool{} == t : ST.SType} & S.IsTest(s, a, e)>

def ValueClaimM(m: Maybe<&2, A.CypherExpr>, s: S.Scope(), a: ST.SAgg, t: ST.SType) -> Type:
  match m:
    case None{}:
      {ST.st_null{} == t : ST.SType}
    case Some{e}:
      S.HasType(s, a, e, t)

def TestClaimM(m: Maybe<&2, A.CypherExpr>, s: S.Scope(), a: ST.SAgg, t: ST.SType) -> Type:
  match m:
    case None{}:
      Unit
    case Some{e}:
      TestClaim(s, a, e, t)

def tests(es: S.Exprs(), +s: S.Scope(), +a: ST.SAgg) -> List<&2, S.Reading>:
  match es:
    case Nil{}:
      Nil{}
    case e <> rest:
      S.as_test{s, a, e} <> tests(rest, s, a)

# the expressions have types, and t is f of them
type Typed<-s: S.Scope(), -a: ST.SAgg, -es: S.Exprs(), -f: List<&2, ST.SType> -> ST.SType, -t: ST.SType> is Data:
  Typed{-ts: S.Types(), d: S.Valid<S.have_types{s, a, es, ts}>, h: {f(ts) == t : ST.SType}}

# t is the type of a list of e's values
type Projected<-s: S.Scope(), -a: ST.SAgg, -e: A.CypherExpr, -t: ST.SType> is Data:
  Projected{-u: ST.SType, h: {ST.st_list{u} == t : ST.SType}, d: S.Valid<S.has_type{s, a, e, u}>}

def ArgsClaim(test: Bool, es: S.Exprs(), s: S.Scope(), a: ST.SAgg, t: ST.SType) -> Type:
  match test:
    case False{}:
      Typed<s, a, es, ts => S.first(ts), t>
    case True{}:
      S.Valid<S.are_valid{tests(es, s, a)}>

def WithinClaim(p: A.CypherPattern, s: S.Scope(), o: S.Scope(), t: ST.SType) -> Type:
  match p:
    case A.cypher_pattern{ps}:
      {ST.st_bool{} == t : ST.SType} & S.Valid<S.are_valid{S.parts_readings(ps, s, o)}>

def ComprehensionClaim(p: A.CypherPattern, w: Maybe<&2, A.CypherExpr>, e: A.CypherExpr, s: S.Scope(), o: S.Scope(), a: ST.SAgg, t: ST.SType) -> Type:
  match p:
    case A.cypher_pattern{ps}:
      S.Valid<S.are_valid{S.parts_readings(ps, s, o)}> & (S.Valid<S.are_valid{S.test_if(s, ST.sagg_forbidden{}, w)}> & Projected<s, ST.local(a), e, t>)

def ArgsOf(read: SEM.SRead, es: S.Exprs(), s: S.Scope(), a: ST.SAgg, t: ST.SType) -> Type:
  match read:
    case SEM.read_args{test}:
      ArgsClaim(test, es, s, a, t)
    case _:
      Unit

def WithinOf(read: SEM.SRead, p: A.CypherPattern, s: S.Scope(), t: ST.SType) -> Type:
  match read:
    case SEM.read_within{o}:
      WithinClaim(p, s, o, t)
    case _:
      Unit

def ComprehensionOf(read: SEM.SRead, p: A.CypherPattern, w: Maybe<&2, A.CypherExpr>, e: A.CypherExpr, s: S.Scope(), a: ST.SAgg, t: ST.SType) -> Type:
  match read:
    case SEM.read_within{o}:
      ComprehensionClaim(p, w, e, s, o, a, t)
    case _:
      Unit

# what an accepted walk over an expression's parts means
def Walked(m: Maybe<&2, A.CypherExpr>, read: SEM.SRead, s: S.Scope(), a: ST.SAgg, t: ST.SType) -> Type:
  match m:
    case Some{A.expr_function{_, es, _}}:
      ArgsOf(read, es, s, a, t)
    case Some{A.expr_pattern{p}}:
      WithinOf(read, p, s, t)
    case Some{A.expr_exists{p}}:
      WithinOf(read, p, s, t)
    case Some{A.expr_pattern_comprehension{_, p, w, e}}:
      ComprehensionOf(read, p, w, e, s, a, t)
    case _:
      Unit

def Claim(m: Maybe<&2, A.CypherExpr>, s: S.Scope(), read: SEM.SRead, a: ST.SAgg, t: ST.SType) -> Type:
  match read:
    case SEM.read_value{}:
      ValueClaimM(m, s, a, t)
    case SEM.read_test{}:
      TestClaimM(m, s, a, t)
    case SEM.read_args{b}:
      Walked(m, SEM.read_args{b}, s, a, t)
    case SEM.read_within{o}:
      Walked(m, SEM.read_within{o}, s, a, t)

# the induction hypothesis for a part of the expression
def IH(m: Maybe<&2, A.CypherExpr>, s: S.Scope(), a: ST.SAgg) -> Type:
  @+rd: SEM.SRead -> @-t: ST.SType -> @h: {SEM.sx(m, s, rd, a) == R.eval_ok{t} : R.CypherEval<ST.SType>} -> Claim(m, s, rd, a, t)

# an expression that has a value, under any reading
def lift(read: SEM.SRead, -s: S.Scope(), -a: ST.SAgg, +e: A.CypherExpr, -t: ST.SType, v: S.HasType(s, a, e, t), o: Walked(Some{e}, read, s, a, t)) -> Claim(Some{e}, s, read, a, t):
  match read:
    case SEM.read_value{}:
      v
    case SEM.read_test{}:
      Inl{v}
    case SEM.read_args{_}:
      o
    case SEM.read_within{_}:
      o

# --- Derivations from parts ---------------------------------------------------------------

def at_eq(-s: S.Scope(), -a: ST.SAgg, -e: A.CypherExpr, -r: ST.SType, -t: ST.SType, h: {r == t : ST.SType}) -> {S.has_type{s, a, e, t} == S.has_type{s, a, e, r} : S.Judgment}:
  %h : {S.has_type{s, a, e, _} == S.has_type{s, a, e, r} : S.Judgment}
  {==}

def at(-s: S.Scope(), -a: ST.SAgg, -e: A.CypherExpr, -r: ST.SType, -t: ST.SType, h: {R.eval_ok{r} == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> {S.has_type{s, a, e, t} == S.has_type{s, a, e, r} : S.Judgment}:
  at_eq(s, a, e, r, t, ok_inj(r, t, h))

def test_close(-s: S.Scope(), -a: ST.SAgg, +e: A.CypherExpr, -u: ST.SType, c: TestClaim(s, a, e, u), hb: {ST.may_be_bool(u) == True{} : Bool}) -> S.IsTest(s, a, e):
  match c:
    case Inl{v}:
      S.TestValue{s, a, e, u, v, hb, {==}}
    case Inr{(_, d)}:
      d

def no_readings() -> S.Valid<S.are_valid{Nil{}}>:
  S.NoReadings{{==}}

def test_if_close(m: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, c: TestClaimM(m, s, a, u), hb: {ST.may_be_bool(u) == True{} : Bool}) -> S.Valid<S.are_valid{S.test_if(s, a, m)}>:
  match m:
    case None{}:
      no_readings()
    case Some{e}:
      S.TestReading{s, a, e, Nil{}, test_close(s, a, e, u, c, hb), no_readings(), {==}}

# an optional part before others
def opt_k(m: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, t: ST.SType, c: ValueClaimM(m, s, a, t), +es: S.Exprs(), ts: S.Types(), d: S.Valid<S.have_types{s, a, es, ts}>, -P: Type, k: @us: List<&2, ST.SType> -> @d2: S.Valid<S.have_types{s, a, S.opt(m, es), us}> -> P) -> P:
  match m:
    case None{}:
      k(ts, d)
    case Some{e}:
      k(t <> ts, S.MoreTypes{s, a, e, es, t, ts, c, d, {==}})

# an optional part alone: its type is the join of none or one
def only_k(m: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, +t: ST.SType, c: ValueClaimM(m, s, a, t), -P: Type, k: @us: List<&2, ST.SType> -> @d2: S.Valid<S.have_types{s, a, S.opt(m, Nil{}), us}> -> @hj: {S.join_all(us) == t : ST.SType} -> P) -> P:
  match m:
    case None{}:
      k(Nil{}, S.NoTypes{s, a, {==}}, c)
    case Some{e}:
      k([t], S.MoreTypes{s, a, e, Nil{}, t, Nil{}, c, S.NoTypes{s, a, {==}}, {==}}, {==})

# --- Inversion of the rules for lists and maps ---

def Inv(j: S.Judgment) -> Type:
  match j:
    case S.has_type{s, a, A.expr_list{es}, t}:
      Typed<s, a, es, ts => ST.st_list{S.join_all(ts)}, t>
    case S.has_type{s, a, A.expr_map{items}, t}:
      Typed<s, a, S.entry_values(items), ts => ST.st_map{}, t>
    case _:
      Unit

def invert(-j: S.Judgment, d: S.Valid<j>) -> Inv(j):
  match d:
    case S.Literal{s, a, v, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_literal{v}, ST.type_of(v)}, of) : Inv(_)
      Unit{}
    case S.Variable{s, a, x, t, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_variable{x}, t}, of) : Inv(_)
      Unit{}
    case S.Parameter{s, a, x, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_parameter{x}, ST.st_any{}}, of) : Inv(_)
      Unit{}
    case S.Property{s, a, e, k, t, r, e1, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_property{e, k}, r}, of) : Inv(_)
      Unit{}
    case S.LabelTest{s, a, e, l, t, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_label_test{e, l}, ST.st_bool{}}, of) : Inv(_)
      Unit{}
    case S.Index{s, a, e, i, t, ti, r, e1, e2, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_index{e, i}, r}, of) : Inv(_)
      Unit{}
    case S.Slice{s, a, e, i, k, by, t, ts, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_slice{e, i, k, by}, ST.slice_type(t)}, of) : Inv(_)
      Unit{}
    case S.Not{s, a, e, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_unary{A.unary_not{}, e}, ST.st_bool{}}, of) : Inv(_)
      Unit{}
    case S.Sign{s, a, op, e, t, e1, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_unary{op, e}, ST.numeric_type(t, ST.st_int{})}, of) : Inv(_)
      Unit{}
    case S.Logic{s, a, op, e, f, h, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_binary{op, e, f}, ST.st_bool{}}, of) : Inv(_)
      Unit{}
    case S.Operator{s, a, op, e, f, t, u, r, e1, e2, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_binary{op, e, f}, r}, of) : Inv(_)
      Unit{}
    case S.Call{s, a, f, es, ts, r, hf, hr, e1, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_function{f, es, False{}}, r}, of) : Inv(_)
      Unit{}
    case S.Aggregate{s, f, es, d, ts, r, hf, e1, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, ST.sagg_allowed{}, A.expr_function{f, es, d}, r}, of) : Inv(_)
      Unit{}
    case S.CountStar{s, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, ST.sagg_allowed{}, A.expr_count_star{}, ST.st_int{}}, of) : Inv(_)
      Unit{}
    case S.Shortest{s, a, f, p, hf, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_function{f, [A.expr_pattern{p}], False{}}, ST.st_any{}}, of) : Inv(_)
      Unit{}
    case S.CaseWhen{s, a, input, c, w, e, rest, other, tc, t, r, e0, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, ST.st_join(t, r)}, of) : Inv(_)
      Unit{}
    case S.CaseElse{s, a, input, other, ti, ts, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_case{input, Nil{}, other}, S.join_all(ts)}, of) : Inv(_)
      Unit{}
    case S.ListOf{s, a, es, ts, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_list{es}, ST.st_list{S.join_all(ts)}}, of) : Inv(_)
      Typed{ts, e1, {==}}
    case S.MapOf{s, a, items, ts, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_map{items}, ST.st_map{}}, of) : Inv(_)
      Typed{ts, e1, {==}}
    case S.Comprehension{s, a, x, e, w, f, t, u, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_list_comprehension{x, e, w, f}, ST.st_list{u}}, of) : Inv(_)
      Unit{}
    case S.Quantifier{s, a, q, x, e, w, t, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_quantifier{q, x, e, w}, ST.st_bool{}}, of) : Inv(_)
      Unit{}
    case S.Reduce{s, a, y, i, x, e, f, ti, t, u, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_reduce{y, i, x, e, f}, ST.st_join(ti, u)}, of) : Inv(_)
      Unit{}
    case S.Exists{s, a, p, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_exists{p}, ST.st_bool{}}, of) : Inv(_)
      Unit{}
    case S.PatternComprehension{s, a, x, p, w, e, t, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_pattern_comprehension{x, p, w, e}, ST.st_list{t}}, of) : Inv(_)
      Unit{}
    case S.ExistsQuery{s, a, q, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_exists_subquery{q}, ST.st_bool{}}, of) : Inv(_)
      Unit{}
    case S.CountQuery{s, a, q, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_count_subquery{q}, ST.st_int{}}, of) : Inv(_)
      Unit{}
    case S.TestValue{s, a, e, t, e1, h, of}:
      %Equal.sym(S.Judgment, j, S.is_test{s, a, e}, of) : Inv(_)
      Unit{}
    case S.TestPattern{s, a, p, h, e1, of}:
      %Equal.sym(S.Judgment, j, S.is_test{s, a, A.expr_pattern{p}}, of) : Inv(_)
      Unit{}
    case S.NoTypes{s, a, of}:
      %Equal.sym(S.Judgment, j, S.have_types{s, a, Nil{}, Nil{}}, of) : Inv(_)
      Unit{}
    case S.MoreTypes{s, a, e, es, t, ts, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.have_types{s, a, e <> es, t <> ts}, of) : Inv(_)
      Unit{}
    case S.NoReadings{of}:
      %Equal.sym(S.Judgment, j, S.are_valid{Nil{}}, of) : Inv(_)
      Unit{}
    case S.ValueReading{s, a, e, t, rs, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.are_valid{S.as_value{s, a, e} <> rs}, of) : Inv(_)
      Unit{}
    case S.TestReading{s, a, e, rs, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.are_valid{S.as_test{s, a, e} <> rs}, of) : Inv(_)
      Unit{}

# --- Soundness, a case at a time ------------------------------------------------------------

def c_property(+b: A.CypherExpr, +k: String, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ih: IH(Some{b}, s, a), h: {SEM.sx(Some{A.expr_property{b, k}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_property{b, k}, t):
  bind_k(SEM.sx(Some{b}, s, SEM.read_value{}, a), u => SEM.typed(ST.property_type(u), SEM.property_error(u)), t, S.HasType(s, a, A.expr_property{b, k}, t), h, +u => hr => hf =>
    typed_k(ST.property_type(u), SEM.property_error(u), t, S.HasType(s, a, A.expr_property{b, k}, t), hf, hp =>
      S.Property{s, a, b, k, u, t, ih(SEM.read_value{}, u, hr), hp, {==}}))

def c_label(+b: A.CypherExpr, +k: String, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ih: IH(Some{b}, s, a), h: {SEM.sx(Some{A.expr_label_test{b, k}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_label_test{b, k}, t):
  first_k(SEM.sx(Some{b}, s, SEM.read_value{}, a), R.eval_ok{ST.st_bool{}}, t, S.HasType(s, a, A.expr_label_test{b, k}, t), h, u => hr => hf =>
    S.LabelTest{s, a, b, k, u, ih(SEM.read_value{}, u, hr), at(s, a, A.expr_label_test{b, k}, ST.st_bool{}, t, hf)})

def c_index(+b: A.CypherExpr, +i: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ib: IH(Some{b}, s, a), ii: IH(Some{i}, s, a), h: {SEM.sx(Some{A.expr_index{b, i}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_index{b, i}, t):
  bind_k(SEM.sx(Some{b}, s, SEM.read_value{}, a), u => SEM.sfirst(SEM.sx(Some{i}, s, SEM.read_value{}, a), SEM.typed(ST.index_type(u), SEM.terr("InvalidArgumentType"))), t, S.HasType(s, a, A.expr_index{b, i}, t), h, +u => hr => hf =>
    first_k(SEM.sx(Some{i}, s, SEM.read_value{}, a), SEM.typed(ST.index_type(u), SEM.terr("InvalidArgumentType")), t, S.HasType(s, a, A.expr_index{b, i}, t), hf, w => hi => hg =>
      typed_k(ST.index_type(u), SEM.terr("InvalidArgumentType"), t, S.HasType(s, a, A.expr_index{b, i}, t), hg, hp =>
        S.Index{s, a, b, i, u, w, t, ib(SEM.read_value{}, u, hr), ii(SEM.read_value{}, w, hi), hp, {==}})))

def c_slice(+b: A.CypherExpr, +i: Maybe<&2, A.CypherExpr>, +k: Maybe<&2, A.CypherExpr>, +by: Maybe<&2, A.CypherExpr>, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ib: IH(Some{b}, s, a), ii: IH(i, s, a), ik: IH(k, s, a), iy: IH(by, s, a), h: {SEM.sx(Some{A.expr_slice{b, i, k, by}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_slice{b, i, k, by}, t):
  bind_k(SEM.sx(Some{b}, s, SEM.read_value{}, a), u => SEM.sfirst(SEM.sx(i, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx(k, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx(by, s, SEM.read_value{}, a), R.eval_ok{ST.slice_type(u)}))), t, S.HasType(s, a, A.expr_slice{b, i, k, by}, t), h, +u => hr => hf =>
    first_k(SEM.sx(i, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx(k, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx(by, s, SEM.read_value{}, a), R.eval_ok{ST.slice_type(u)})), t, S.HasType(s, a, A.expr_slice{b, i, k, by}, t), hf, ui => hi => hg =>
      first_k(SEM.sx(k, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx(by, s, SEM.read_value{}, a), R.eval_ok{ST.slice_type(u)}), t, S.HasType(s, a, A.expr_slice{b, i, k, by}, t), hg, uk => hk => hj =>
        first_k(SEM.sx(by, s, SEM.read_value{}, a), R.eval_ok{ST.slice_type(u)}, t, S.HasType(s, a, A.expr_slice{b, i, k, by}, t), hj, uy => hy => hl =>
          opt_k(by, s, a, uy, iy(SEM.read_value{}, uy, hy), Nil{}, Nil{}, S.NoTypes{s, a, {==}}, S.HasType(s, a, A.expr_slice{b, i, k, by}, t), ty => dy =>
            opt_k(k, s, a, uk, ik(SEM.read_value{}, uk, hk), S.opt(by, Nil{}), ty, dy, S.HasType(s, a, A.expr_slice{b, i, k, by}, t), tk => dk =>
              opt_k(i, s, a, ui, ii(SEM.read_value{}, ui, hi), S.opt(k, S.opt(by, Nil{})), tk, dk, S.HasType(s, a, A.expr_slice{b, i, k, by}, t), ts => ds =>
                S.Slice{s, a, b, i, k, by, u, ts, ib(SEM.read_value{}, u, hr), ds, at(s, a, A.expr_slice{b, i, k, by}, ST.slice_type(u), t, hl)})))))))

# an expression whose truth is accepted
def tested(+e: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ih: IH(Some{e}, s, a), h: {SEM.sx_test(SEM.sx(Some{e}, s, SEM.read_test{}, a)) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> {ST.st_bool{} == t : ST.SType} & S.IsTest(s, a, e):
  test_k(SEM.sx(Some{e}, s, SEM.read_test{}, a), t, {ST.st_bool{} == t : ST.SType} & S.IsTest(s, a, e), h, +u => hr => hb => ht =>
    (ht, test_close(s, a, e, u, ih(SEM.read_test{}, u, hr), hb)))

def not_of(+e: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, d: {ST.st_bool{} == t : ST.SType} & S.IsTest(s, a, e)) -> S.HasType(s, a, A.expr_unary{A.unary_not{}, e}, t):
  match d:
    case (ht, d1):
      S.Not{s, a, e, d1, at_eq(s, a, A.expr_unary{A.unary_not{}, e}, ST.st_bool{}, t, ht)}

def c_sign(+op: A.CypherUnaryOp, hs: {S.is_sign(op) == True{} : Bool}, +e: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ih: IH(Some{e}, s, a), h: {SEM.sbind(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => R.eval_ok{ST.numeric_type(u, ST.st_int{})}) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_unary{op, e}, t):
  bind_k(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => R.eval_ok{ST.numeric_type(u, ST.st_int{})}, t, S.HasType(s, a, A.expr_unary{op, e}, t), h, +u => hr => hf =>
    S.Sign{s, a, op, e, u, ih(SEM.read_value{}, u, hr), hs, at(s, a, A.expr_unary{op, e}, ST.numeric_type(u, ST.st_int{}), t, hf)})

def c_unary(op: A.CypherUnaryOp, +e: A.CypherExpr, +s: S.Scope(), -read: SEM.SRead, +a: ST.SAgg, -t: ST.SType, ih: IH(Some{e}, s, a), h: {SEM.sx(Some{A.expr_unary{op, e}}, s, read, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_unary{op, e}, t):
  match op:
    case A.unary_not{}:
      not_of(e, s, a, t, tested(e, s, a, t, ih, h))
    case A.unary_plus{}:
      c_sign(A.unary_plus{}, {==}, e, s, a, t, ih, h)
    case A.unary_minus{}:
      c_sign(A.unary_minus{}, {==}, e, s, a, t, ih, h)

def logic_of(+op: A.CypherBinaryOp, hl: {ST.is_logic(op) == True{} : Bool}, +e: A.CypherExpr, +f: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, d: S.IsTest(s, a, e), c: {ST.st_bool{} == t : ST.SType} & S.IsTest(s, a, f)) -> S.HasType(s, a, A.expr_binary{op, e, f}, t):
  match c:
    case (ht, d2):
      S.Logic{s, a, op, e, f, hl, d, d2, at_eq(s, a, A.expr_binary{op, e, f}, ST.st_bool{}, t, ht)}

def snd_test(+e: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, c: {ST.st_bool{} == t : ST.SType} & S.IsTest(s, a, e)) -> S.IsTest(s, a, e):
  match c:
    case (_, d):
      d

def c_logic(+op: A.CypherBinaryOp, hl: {ST.is_logic(op) == True{} : Bool}, +e: A.CypherExpr, +f: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ie: IH(Some{e}, s, a), if: IH(Some{f}, s, a), h: {SEM.sfirst(SEM.sx_test(SEM.sx(Some{e}, s, SEM.read_test{}, a)), SEM.sx_test(SEM.sx(Some{f}, s, SEM.read_test{}, a))) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_binary{op, e, f}, t):
  first_k(SEM.sx_test(SEM.sx(Some{e}, s, SEM.read_test{}, a)), SEM.sx_test(SEM.sx(Some{f}, s, SEM.read_test{}, a)), t, S.HasType(s, a, A.expr_binary{op, e, f}, t), h, u => hr => hf =>
    logic_of(op, hl, e, f, s, a, t, snd_test(e, s, a, u, tested(e, s, a, u, ie, hr)), tested(f, s, a, t, if, hf)))

def c_operator(+op: A.CypherBinaryOp, +e: A.CypherExpr, +f: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ie: IH(Some{e}, s, a), if: IH(Some{f}, s, a), h: {SEM.sbind(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{f}, s, SEM.read_value{}, a), w => SEM.typed(ST.operator_type(op, u, w), SEM.serr("InvalidArgumentType")))) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_binary{op, e, f}, t):
  bind_k(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{f}, s, SEM.read_value{}, a), w => SEM.typed(ST.operator_type(op, u, w), SEM.serr("InvalidArgumentType"))), t, S.HasType(s, a, A.expr_binary{op, e, f}, t), h, +u => hr => hf =>
    bind_k(SEM.sx(Some{f}, s, SEM.read_value{}, a), w => SEM.typed(ST.operator_type(op, u, w), SEM.serr("InvalidArgumentType")), t, S.HasType(s, a, A.expr_binary{op, e, f}, t), hf, +w => hw => hg =>
      typed_k(ST.operator_type(op, u, w), SEM.serr("InvalidArgumentType"), t, S.HasType(s, a, A.expr_binary{op, e, f}, t), hg, hp =>
        S.Operator{s, a, op, e, f, u, w, t, ie(SEM.read_value{}, u, hr), if(SEM.read_value{}, w, hw), hp, {==}})))

def c_binary(op: A.CypherBinaryOp, +e: A.CypherExpr, +f: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ie: IH(Some{e}, s, a), if: IH(Some{f}, s, a), h: {SEM.sx(Some{A.expr_binary{op, e, f}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_binary{op, e, f}, t):
  match op:
    case A.binary_or{}:
      c_logic(A.binary_or{}, {==}, e, f, s, a, t, ie, if, h)
    case A.binary_xor{}:
      c_logic(A.binary_xor{}, {==}, e, f, s, a, t, ie, if, h)
    case A.binary_and{}:
      c_logic(A.binary_and{}, {==}, e, f, s, a, t, ie, if, h)
    case A.binary_eq{}:
      c_operator(A.binary_eq{}, e, f, s, a, t, ie, if, h)
    case A.binary_neq{}:
      c_operator(A.binary_neq{}, e, f, s, a, t, ie, if, h)
    case A.binary_lt{}:
      c_operator(A.binary_lt{}, e, f, s, a, t, ie, if, h)
    case A.binary_le{}:
      c_operator(A.binary_le{}, e, f, s, a, t, ie, if, h)
    case A.binary_gt{}:
      c_operator(A.binary_gt{}, e, f, s, a, t, ie, if, h)
    case A.binary_ge{}:
      c_operator(A.binary_ge{}, e, f, s, a, t, ie, if, h)
    case A.binary_in{}:
      c_operator(A.binary_in{}, e, f, s, a, t, ie, if, h)
    case A.binary_starts_with{}:
      c_operator(A.binary_starts_with{}, e, f, s, a, t, ie, if, h)
    case A.binary_ends_with{}:
      c_operator(A.binary_ends_with{}, e, f, s, a, t, ie, if, h)
    case A.binary_contains{}:
      c_operator(A.binary_contains{}, e, f, s, a, t, ie, if, h)
    case A.binary_add{}:
      c_operator(A.binary_add{}, e, f, s, a, t, ie, if, h)
    case A.binary_sub{}:
      c_operator(A.binary_sub{}, e, f, s, a, t, ie, if, h)
    case A.binary_mul{}:
      c_operator(A.binary_mul{}, e, f, s, a, t, ie, if, h)
    case A.binary_div{}:
      c_operator(A.binary_div{}, e, f, s, a, t, ie, if, h)
    case A.binary_mod{}:
      c_operator(A.binary_mod{}, e, f, s, a, t, ie, if, h)
    case A.binary_pow{}:
      c_operator(A.binary_pow{}, e, f, s, a, t, ie, if, h)
    case A.binary_is_null{}:
      c_operator(A.binary_is_null{}, e, f, s, a, t, ie, if, h)
    case A.binary_is_not_null{}:
      c_operator(A.binary_is_not_null{}, e, f, s, a, t, ie, if, h)

# --- Calls ---

# the answer for a call's arguments, where their truth (test) or their values
# are read, under the flag b
def arguments(e: A.CypherExpr, name: String, rest: S.Exprs(), distinct: Bool, +s: S.Scope(), +test: Bool, +b: ST.SAgg) -> Ans():
  SEM.sbind(SEM.sx_operand(test, SEM.sx(Some{e}, s, SEM.read_of(test), b)), u => SEM.sfirst(SEM.sx(Some{A.expr_function{name, rest, distinct}}, s, SEM.read_args{test}, b), R.eval_ok{u}))

def more_types(+e: A.CypherExpr, +es: S.Exprs(), -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, -w: ST.SType, -t: ST.SType, d: S.HasType(s, a, e, u), c: Typed<s, a, es, ts => S.first(ts), w>, h: {u == t : ST.SType}) -> Typed<s, a, e <> es, ts => S.first(ts), t>:
  match c:
    case Typed{ts, ds, _}:
      Typed{u <> ts, S.MoreTypes{s, a, e, es, u, ts, d, ds, {==}}, h}

def arguments_sound(test: Bool, +e: A.CypherExpr, +name: String, +rest: S.Exprs(), +distinct: Bool, +s: S.Scope(), +b: ST.SAgg, -t: ST.SType, ie: IH(Some{e}, s, b), ir: IH(Some{A.expr_function{name, rest, distinct}}, s, b), h: {arguments(e, name, rest, distinct, s, test, b) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> ArgsClaim(test, e <> rest, s, b, t):
  match test:
    case False{}:
      bind_k(SEM.sx(Some{e}, s, SEM.read_value{}, b), u => SEM.sfirst(SEM.sx(Some{A.expr_function{name, rest, distinct}}, s, SEM.read_args{False{}}, b), R.eval_ok{u}), t, ArgsClaim(False{}, e <> rest, s, b, t), h, +u => hr => hf =>
        first_k(SEM.sx(Some{A.expr_function{name, rest, distinct}}, s, SEM.read_args{False{}}, b), R.eval_ok{u}, t, ArgsClaim(False{}, e <> rest, s, b, t), hf, w => hw => hg =>
          more_types(e, rest, s, b, u, w, t, ie(SEM.read_value{}, u, hr), ir(SEM.read_args{False{}}, w, hw), ok_inj(u, t, hg))))
    case True{}:
      bind_k(SEM.sx_test(SEM.sx(Some{e}, s, SEM.read_test{}, b)), u => SEM.sfirst(SEM.sx(Some{A.expr_function{name, rest, distinct}}, s, SEM.read_args{True{}}, b), R.eval_ok{u}), t, ArgsClaim(True{}, e <> rest, s, b, t), h, +u => hr => hf =>
        first_k(SEM.sx(Some{A.expr_function{name, rest, distinct}}, s, SEM.read_args{True{}}, b), R.eval_ok{u}, t, ArgsClaim(True{}, e <> rest, s, b, t), hf, w => hw => hg =>
          S.TestReading{s, b, e, tests(rest, s, b), snd_test(e, s, b, u, tested(e, s, b, u, ie, hr)), ir(SEM.read_args{True{}}, w, hw), {==}}))

def no_arguments(test: Bool, -s: S.Scope(), -b: ST.SAgg, -t: ST.SType, h: {R.eval_ok{ST.st_null{}} == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> ArgsClaim(test, Nil{}, s, b, t):
  match test:
    case False{}:
      Typed{Nil{}, S.NoTypes{s, b, {==}}, ok_inj(ST.st_null{}, t, h)}
    case True{}:
      no_readings()

# the arguments' answer (w) and what it means when it is ok
def ArgsIH(-w: @test: Bool -> @b: ST.SAgg -> R.CypherEval<ST.SType>, +es: S.Exprs(), -s: S.Scope()) -> Type:
  @+test: Bool -> @+b: ST.SAgg -> @-t: ST.SType -> @h: {w(test, b) == R.eval_ok{t} : R.CypherEval<ST.SType>} -> ArgsClaim(test, es, s, b, t)

# what the check does with a call that is not an argument list's walk
def called(+c: SEM.SCall, +name: String, +a: ST.SAgg, w: @test: Bool -> @b: ST.SAgg -> R.CypherEval<ST.SType>) -> Ans():
  SEM.sx_called(c, name, a, w(SEM.call_reads_test(c), SEM.call_agg(c, a)))

def call_of(+name: String, +es: S.Exprs(), -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, -t: ST.SType, hf: {ST.function_kind(String.to_lower(name)) == ST.function_plain{} : ST.SFunction}, hr: {ST.is_free_rand(String.to_lower(name), a) == False{} : Bool}, c: Typed<s, a, es, ts => S.first(ts), u>, h: {ST.call_type(String.to_lower(name), u) == Some{t} : Maybe<&2, ST.SType>}) -> S.HasType(s, a, A.expr_function{name, es, False{}}, t):
  match c:
    case Typed{ts, d, e}:
      S.Call{s, a, name, es, ts, t, hf, hr, d, (%Equal.sym(ST.SType, S.first(ts), u, e) : {ST.call_type(String.to_lower(name), _) == Some{t} : Maybe<&2, ST.SType>}; h), {==}}

def aggregate_of(+name: String, +es: S.Exprs(), -distinct: Bool, -s: S.Scope(), -u: ST.SType, -t: ST.SType, hf: {ST.function_kind(String.to_lower(name)) == ST.function_aggregate{} : ST.SFunction}, c: Typed<s, ST.sagg_inside{}, es, ts => S.first(ts), u>, h: {ST.call_type(String.to_lower(name), u) == Some{t} : Maybe<&2, ST.SType>}) -> S.HasType(s, ST.sagg_allowed{}, A.expr_function{name, es, distinct}, t):
  match c:
    case Typed{ts, d, e}:
      S.Aggregate{s, name, es, distinct, ts, t, hf, d, (%Equal.sym(ST.SType, S.first(ts), u, e) : {ST.call_type(String.to_lower(name), _) == Some{t} : Maybe<&2, ST.SType>}; h), {==}}

def typed_call_k(+name: String, first: Ans(), -t: ST.SType, -P: Type, h: {SEM.sx_call_type(name, first) == R.eval_ok{t} : R.CypherEval<ST.SType>}, k: @u: ST.SType -> @hr: {first == R.eval_ok{u} : R.CypherEval<ST.SType>} -> @hc: {ST.call_type(String.to_lower(name), u) == Some{t} : Maybe<&2, ST.SType>} -> P) -> P:
  bind_k(first, u => SEM.typed(ST.call_type(String.to_lower(name), u), SEM.serr("InvalidArgumentType")), t, P, h, +u => hr => hf =>
    typed_k(ST.call_type(String.to_lower(name), u), SEM.serr("InvalidArgumentType"), t, P, hf, hc => k(u, hr, hc)))

def c_plain(distinct: Bool, rand: Bool, +name: String, +es: S.Exprs(), +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, hr: {ST.is_free_rand(String.to_lower(name), a) == rand : Bool}, hf: {ST.function_kind(String.to_lower(name)) == ST.function_plain{} : ST.SFunction}, w: @test: Bool -> @b: ST.SAgg -> R.CypherEval<ST.SType>, iw: ArgsIH(w, es, s), h: {called(SEM.sx_plain_call(distinct, rand), name, a, w) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_function{name, es, distinct}, t):
  match distinct rand:
    case False{} False{}:
      typed_call_k(name, w(False{}, a), t, S.HasType(s, a, A.expr_function{name, es, False{}}, t), h, u => hw => hc =>
        call_of(name, es, s, a, u, t, hf, hr, iw(False{}, a, u, hw), hc))
    case True{} False{}:
      no_error(S.HasType(s, a, A.expr_function{name, es, True{}}, t), SEM.serr("InvalidAggregation"), t, h)
    case False{} True{}:
      no_error(S.HasType(s, a, A.expr_function{name, es, False{}}, t), SEM.serr("NonConstantExpression"), t, h)
    case True{} True{}:
      no_error(S.HasType(s, a, A.expr_function{name, es, True{}}, t), SEM.serr("NonConstantExpression"), t, h)

def c_aggregate(a: ST.SAgg, +name: String, +es: S.Exprs(), -distinct: Bool, +s: S.Scope(), -t: ST.SType, hf: {ST.function_kind(String.to_lower(name)) == ST.function_aggregate{} : ST.SFunction}, w: @test: Bool -> @b: ST.SAgg -> R.CypherEval<ST.SType>, iw: ArgsIH(w, es, s), h: {called(SEM.call_aggregate{}, name, a, w) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_function{name, es, distinct}, t):
  match a:
    case ST.sagg_allowed{}:
      typed_call_k(name, w(False{}, ST.sagg_inside{}), t, S.HasType(s, ST.sagg_allowed{}, A.expr_function{name, es, distinct}, t), h, u => hw => hc =>
        aggregate_of(name, es, distinct, s, u, t, hf, iw(False{}, ST.sagg_inside{}, u, hw), hc))
    case ST.sagg_forbidden{}:
      no_error(S.HasType(s, ST.sagg_forbidden{}, A.expr_function{name, es, distinct}, t), SEM.serr("InvalidAggregation"), t, h)
    case ST.sagg_inside{}:
      no_error(S.HasType(s, ST.sagg_inside{}, A.expr_function{name, es, distinct}, t), SEM.serr("NestedAggregation"), t, h)

# the first of some valid tests
def HeadTest(j: S.Judgment) -> Type:
  match j:
    case S.are_valid{S.as_test{s, a, e} <> _}:
      S.IsTest(s, a, e)
    case _:
      Unit

def head_test(-j: S.Judgment, d: S.Valid<j>) -> HeadTest(j):
  match d:
    case S.Literal{s, a, v, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_literal{v}, ST.type_of(v)}, of) : HeadTest(_)
      Unit{}
    case S.Variable{s, a, x, t, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_variable{x}, t}, of) : HeadTest(_)
      Unit{}
    case S.Parameter{s, a, x, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_parameter{x}, ST.st_any{}}, of) : HeadTest(_)
      Unit{}
    case S.Property{s, a, e, k, t, r, e1, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_property{e, k}, r}, of) : HeadTest(_)
      Unit{}
    case S.LabelTest{s, a, e, l, t, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_label_test{e, l}, ST.st_bool{}}, of) : HeadTest(_)
      Unit{}
    case S.Index{s, a, e, i, t, ti, r, e1, e2, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_index{e, i}, r}, of) : HeadTest(_)
      Unit{}
    case S.Slice{s, a, e, i, k, by, t, ts, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_slice{e, i, k, by}, ST.slice_type(t)}, of) : HeadTest(_)
      Unit{}
    case S.Not{s, a, e, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_unary{A.unary_not{}, e}, ST.st_bool{}}, of) : HeadTest(_)
      Unit{}
    case S.Sign{s, a, op, e, t, e1, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_unary{op, e}, ST.numeric_type(t, ST.st_int{})}, of) : HeadTest(_)
      Unit{}
    case S.Logic{s, a, op, e, f, h, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_binary{op, e, f}, ST.st_bool{}}, of) : HeadTest(_)
      Unit{}
    case S.Operator{s, a, op, e, f, t, u, r, e1, e2, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_binary{op, e, f}, r}, of) : HeadTest(_)
      Unit{}
    case S.Call{s, a, f, es, ts, r, hf, hr, e1, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_function{f, es, False{}}, r}, of) : HeadTest(_)
      Unit{}
    case S.Aggregate{s, f, es, d, ts, r, hf, e1, h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, ST.sagg_allowed{}, A.expr_function{f, es, d}, r}, of) : HeadTest(_)
      Unit{}
    case S.CountStar{s, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, ST.sagg_allowed{}, A.expr_count_star{}, ST.st_int{}}, of) : HeadTest(_)
      Unit{}
    case S.Shortest{s, a, f, p, hf, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_function{f, [A.expr_pattern{p}], False{}}, ST.st_any{}}, of) : HeadTest(_)
      Unit{}
    case S.CaseWhen{s, a, input, c, w, e, rest, other, tc, t, r, e0, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, ST.st_join(t, r)}, of) : HeadTest(_)
      Unit{}
    case S.CaseElse{s, a, input, other, ti, ts, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_case{input, Nil{}, other}, S.join_all(ts)}, of) : HeadTest(_)
      Unit{}
    case S.ListOf{s, a, es, ts, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_list{es}, ST.st_list{S.join_all(ts)}}, of) : HeadTest(_)
      Unit{}
    case S.MapOf{s, a, items, ts, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_map{items}, ST.st_map{}}, of) : HeadTest(_)
      Unit{}
    case S.Comprehension{s, a, x, e, w, f, t, u, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_list_comprehension{x, e, w, f}, ST.st_list{u}}, of) : HeadTest(_)
      Unit{}
    case S.Quantifier{s, a, q, x, e, w, t, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_quantifier{q, x, e, w}, ST.st_bool{}}, of) : HeadTest(_)
      Unit{}
    case S.Reduce{s, a, y, i, x, e, f, ti, t, u, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_reduce{y, i, x, e, f}, ST.st_join(ti, u)}, of) : HeadTest(_)
      Unit{}
    case S.Exists{s, a, p, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_exists{p}, ST.st_bool{}}, of) : HeadTest(_)
      Unit{}
    case S.PatternComprehension{s, a, x, p, w, e, t, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_pattern_comprehension{x, p, w, e}, ST.st_list{t}}, of) : HeadTest(_)
      Unit{}
    case S.ExistsQuery{s, a, q, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_exists_subquery{q}, ST.st_bool{}}, of) : HeadTest(_)
      Unit{}
    case S.CountQuery{s, a, q, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_count_subquery{q}, ST.st_int{}}, of) : HeadTest(_)
      Unit{}
    case S.TestValue{s, a, e, t, e1, h, of}:
      %Equal.sym(S.Judgment, j, S.is_test{s, a, e}, of) : HeadTest(_)
      Unit{}
    case S.TestPattern{s, a, p, h, e1, of}:
      %Equal.sym(S.Judgment, j, S.is_test{s, a, A.expr_pattern{p}}, of) : HeadTest(_)
      Unit{}
    case S.NoTypes{s, a, of}:
      %Equal.sym(S.Judgment, j, S.have_types{s, a, Nil{}, Nil{}}, of) : HeadTest(_)
      Unit{}
    case S.MoreTypes{s, a, e, es, t, ts, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.have_types{s, a, e <> es, t <> ts}, of) : HeadTest(_)
      Unit{}
    case S.NoReadings{of}:
      %Equal.sym(S.Judgment, j, S.are_valid{Nil{}}, of) : HeadTest(_)
      Unit{}
    case S.ValueReading{s, a, e, t, rs, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.are_valid{S.as_value{s, a, e} <> rs}, of) : HeadTest(_)
      Unit{}
    case S.TestReading{s, a, e, rs, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.are_valid{S.as_test{s, a, e} <> rs}, of) : HeadTest(_)
      e1

def shortest_of(+name: String, +p: A.CypherPattern, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, hf: {ST.function_kind(String.to_lower(name)) == ST.function_shortest{} : ST.SFunction}, d: S.Valid<S.are_valid{[S.as_test{s, a, A.expr_pattern{p}}]}>, h: {R.eval_ok{ST.st_any{}} == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_function{name, [A.expr_pattern{p}], False{}}, t):
  S.Shortest{s, a, name, p, hf, head_test(S.are_valid{[S.as_test{s, a, A.expr_pattern{p}}]}, d), at(s, a, A.expr_function{name, [A.expr_pattern{p}], False{}}, ST.st_any{}, t, h)}

# (the arguments of a shortestPath that is refused)
def not_one_pattern(distinct: Bool, +name: String, +es: S.Exprs(), -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, w: @test: Bool -> @b: ST.SAgg -> R.CypherEval<ST.SType>, h: {called(SEM.sx_shortest_call(False{}, distinct), name, a, w) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_function{name, es, distinct}, t):
  match distinct:
    case True{}:
      no_error(S.HasType(s, a, A.expr_function{name, es, True{}}, t), SEM.serr("UnexpectedSyntax"), t, h)
    case False{}:
      no_error(S.HasType(s, a, A.expr_function{name, es, False{}}, t), SEM.serr("UnexpectedSyntax"), t, h)

def c_shortest(es: S.Exprs(), distinct: Bool, +name: String, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, hf: {ST.function_kind(String.to_lower(name)) == ST.function_shortest{} : ST.SFunction}, w: @test: Bool -> @b: ST.SAgg -> R.CypherEval<ST.SType>, iw: ArgsIH(w, es, s), h: {called(SEM.sx_shortest_call(SEM.is_one_pattern(es), distinct), name, a, w) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_function{name, es, distinct}, t):
  match es:
    case Nil{}:
      not_one_pattern(distinct, name, Nil{}, s, a, t, w, h)
    case A.expr_literal{v} <> ys:
      not_one_pattern(distinct, name, A.expr_literal{v} <> ys, s, a, t, w, h)
    case A.expr_variable{v} <> ys:
      not_one_pattern(distinct, name, A.expr_variable{v} <> ys, s, a, t, w, h)
    case A.expr_parameter{v} <> ys:
      not_one_pattern(distinct, name, A.expr_parameter{v} <> ys, s, a, t, w, h)
    case A.expr_property{b, n} <> ys:
      not_one_pattern(distinct, name, A.expr_property{b, n} <> ys, s, a, t, w, h)
    case A.expr_label_test{b, n} <> ys:
      not_one_pattern(distinct, name, A.expr_label_test{b, n} <> ys, s, a, t, w, h)
    case A.expr_index{b, i} <> ys:
      not_one_pattern(distinct, name, A.expr_index{b, i} <> ys, s, a, t, w, h)
    case A.expr_slice{b, i, j, k} <> ys:
      not_one_pattern(distinct, name, A.expr_slice{b, i, j, k} <> ys, s, a, t, w, h)
    case A.expr_unary{o, x} <> ys:
      not_one_pattern(distinct, name, A.expr_unary{o, x} <> ys, s, a, t, w, h)
    case A.expr_binary{o, x, y} <> ys:
      not_one_pattern(distinct, name, A.expr_binary{o, x, y} <> ys, s, a, t, w, h)
    case A.expr_function{n, xs, d} <> ys:
      not_one_pattern(distinct, name, A.expr_function{n, xs, d} <> ys, s, a, t, w, h)
    case A.expr_case{i, bs, f} <> ys:
      not_one_pattern(distinct, name, A.expr_case{i, bs, f} <> ys, s, a, t, w, h)
    case A.expr_list{xs} <> ys:
      not_one_pattern(distinct, name, A.expr_list{xs} <> ys, s, a, t, w, h)
    case A.expr_map{xs} <> ys:
      not_one_pattern(distinct, name, A.expr_map{xs} <> ys, s, a, t, w, h)
    case A.expr_list_comprehension{v, l, c, f} <> ys:
      not_one_pattern(distinct, name, A.expr_list_comprehension{v, l, c, f} <> ys, s, a, t, w, h)
    case A.expr_pattern{p} <> Nil{}:
      match distinct:
        case True{}:
          no_error(S.HasType(s, a, A.expr_function{name, [A.expr_pattern{p}], True{}}, t), SEM.serr("UnexpectedSyntax"), t, h)
        case False{}:
          first_k(w(True{}, a), R.eval_ok{ST.st_any{}}, t, S.HasType(s, a, A.expr_function{name, [A.expr_pattern{p}], False{}}, t), h, u => hw => hg =>
            shortest_of(name, p, s, a, t, hf, iw(True{}, a, u, hw), hg))
    case A.expr_pattern{p} <> (y <> ys):
      not_one_pattern(distinct, name, A.expr_pattern{p} <> (y <> ys), s, a, t, w, h)
    case A.expr_count_star{} <> ys:
      not_one_pattern(distinct, name, A.expr_count_star{} <> ys, s, a, t, w, h)
    case A.expr_star{} <> ys:
      not_one_pattern(distinct, name, A.expr_star{} <> ys, s, a, t, w, h)
    case A.expr_all{} <> ys:
      not_one_pattern(distinct, name, A.expr_all{} <> ys, s, a, t, w, h)
    case A.expr_quantifier{k, v, l, c} <> ys:
      not_one_pattern(distinct, name, A.expr_quantifier{k, v, l, c} <> ys, s, a, t, w, h)
    case A.expr_exists{p} <> ys:
      not_one_pattern(distinct, name, A.expr_exists{p} <> ys, s, a, t, w, h)
    case A.expr_exists_subquery{q} <> ys:
      not_one_pattern(distinct, name, A.expr_exists_subquery{q} <> ys, s, a, t, w, h)
    case A.expr_count_subquery{q} <> ys:
      not_one_pattern(distinct, name, A.expr_count_subquery{q} <> ys, s, a, t, w, h)
    case A.expr_pattern_comprehension{v, p, c, f} <> ys:
      not_one_pattern(distinct, name, A.expr_pattern_comprehension{v, p, c, f} <> ys, s, a, t, w, h)
    case A.expr_reduce{v, i, x, l, f} <> ys:
      not_one_pattern(distinct, name, A.expr_reduce{v, i, x, l, f} <> ys, s, a, t, w, h)

def c_named(kind: ST.SFunction, +name: String, es: S.Exprs(), distinct: Bool, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, hk: {ST.function_kind(String.to_lower(name)) == kind : ST.SFunction}, w: @test: Bool -> @b: ST.SAgg -> R.CypherEval<ST.SType>, iw: ArgsIH(w, es, s), h: {called(SEM.sx_name_call(kind, String.to_lower(name), distinct, es, a), name, a, w) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_function{name, es, distinct}, t):
  match kind:
    case ST.function_aggregate{}:
      c_aggregate(a, name, es, distinct, s, t, hk, w, iw, h)
    case ST.function_shortest{}:
      c_shortest(es, distinct, name, s, a, t, hk, w, iw, h)
    case ST.function_plain{}:
      c_plain(distinct, ST.is_free_rand(String.to_lower(name), a), name, es, s, a, t, {==}, hk, w, iw, h)
    case ST.function_unknown{}:
      no_error(S.HasType(s, a, A.expr_function{name, es, distinct}, t), SEM.serr("UnknownFunction"), t, h)

def c_call(read: SEM.SRead, +name: String, es: S.Exprs(), distinct: Bool, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, w: @test: Bool -> @b: ST.SAgg -> R.CypherEval<ST.SType>, iw: ArgsIH(w, es, s), h: {called(SEM.sx_call(read, name, distinct, es, a), name, a, w) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> Claim(Some{A.expr_function{name, es, distinct}}, s, read, a, t):
  match read:
    case SEM.read_args{+test}:
      iw(test, a, t, h)
    case SEM.read_value{}:
      c_named(ST.function_kind(String.to_lower(name)), name, es, distinct, s, a, t, {==}, w, iw, h)
    case SEM.read_test{}:
      Inl{c_named(ST.function_kind(String.to_lower(name)), name, es, distinct, s, a, t, {==}, w, iw, h)}
    case SEM.read_within{_}:
      Unit{}

# --- CASE, collections, comprehensions ---

def c_case_end(+input: Maybe<&2, A.CypherExpr>, +other: Maybe<&2, A.CypherExpr>, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ii: IH(input, s, a), io: IH(other, s, a), h: {SEM.sx(Some{A.expr_case{input, Nil{}, other}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_case{input, Nil{}, other}, t):
  first_k(SEM.sx(input, s, SEM.read_value{}, a), SEM.sx(other, s, SEM.read_value{}, a), t, S.HasType(s, a, A.expr_case{input, Nil{}, other}, t), h, +u => hr => hf =>
    live_k(SEM.sx(other, s, SEM.read_value{}, a), t, S.HasType(s, a, A.expr_case{input, Nil{}, other}, t), hf, +v => hv => hu =>
      only_k(input, s, a, u, ii(SEM.read_value{}, u, hr), S.HasType(s, a, A.expr_case{input, Nil{}, other}, t), ti => di => ji =>
        only_k(other, s, a, v, io(SEM.read_value{}, v, hv), S.HasType(s, a, A.expr_case{input, Nil{}, other}, t), ts => ds => js =>
          S.CaseElse{s, a, input, other, ti, ts, di, ds, at_eq(s, a, A.expr_case{input, Nil{}, other}, S.join_all(ts), t, Equal.trans(ST.SType, S.join_all(ts), v, t, js, hu))}))))

def when_sound(input: Maybe<&2, A.CypherExpr>, +w: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ih: IH(Some{w}, s, a), h: {SEM.sx_operand(Maybe.is_none(&2, A.CypherExpr, input), SEM.sx(Some{w}, s, SEM.read_of(Maybe.is_none(&2, A.CypherExpr, input)), a)) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.Valid<S.are_valid{[S.when_reading(input, s, a, w)]}>:
  match input:
    case None{}:
      S.TestReading{s, a, w, Nil{}, snd_test(w, s, a, t, tested(w, s, a, t, ih, h)), no_readings(), {==}}
    case Some{_}:
      S.ValueReading{s, a, w, t, Nil{}, ih(SEM.read_value{}, t, h), no_readings(), {==}}

def c_case_when(+input: Maybe<&2, A.CypherExpr>, +c: Maybe<&2, A.CypherExpr>, +w: A.CypherExpr, +e: A.CypherExpr, +rest: List<&2, A.CypherCaseBranch>, +other: Maybe<&2, A.CypherExpr>, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ic: IH(c, s, a), iw: IH(Some{w}, s, a), ie: IH(Some{e}, s, a), ir: IH(Some{A.expr_case{input, rest, other}}, s, a), h: {SEM.sx(Some{A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, t):
  +test = Maybe.is_none(&2, A.CypherExpr, input)
  first_k(SEM.sx(c, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx_operand(test, SEM.sx(Some{w}, s, SEM.read_of(test), a)), SEM.sbind(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{A.expr_case{input, rest, other}}, s, SEM.read_value{}, a), v => R.eval_ok{ST.st_join(u, v)}))), t, S.HasType(s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, t), h, +tc => hc => h1 =>
    first_k(SEM.sx_operand(test, SEM.sx(Some{w}, s, SEM.read_of(test), a)), SEM.sbind(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{A.expr_case{input, rest, other}}, s, SEM.read_value{}, a), v => R.eval_ok{ST.st_join(u, v)})), t, S.HasType(s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, t), h1, tw => hw => h2 =>
      bind_k(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{A.expr_case{input, rest, other}}, s, SEM.read_value{}, a), v => R.eval_ok{ST.st_join(u, v)}), t, S.HasType(s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, t), h2, +u => hu => h3 =>
        bind_k(SEM.sx(Some{A.expr_case{input, rest, other}}, s, SEM.read_value{}, a), v => R.eval_ok{ST.st_join(u, v)}, t, S.HasType(s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, t), h3, +v => hv => h4 =>
          only_k(c, s, a, tc, ic(SEM.read_value{}, tc, hc), S.HasType(s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, t), ts => ds => js =>
            S.CaseWhen{s, a, input, c, w, e, rest, other, ts, u, v, ds, when_sound(input, w, s, a, tw, iw, hw), ie(SEM.read_value{}, u, hu), ir(SEM.read_value{}, v, hv), at(s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, ST.st_join(u, v), t, h4)})))))

def list_of(+e: A.CypherExpr, +es: S.Exprs(), -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, -v: ST.SType, -t: ST.SType, d: S.HasType(s, a, e, u), c: Typed<s, a, es, ts => ST.st_list{S.join_all(ts)}, v>, h: {R.eval_ok{ST.st_list{ST.st_join(u, ST.st_elem(v))}} == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_list{e <> es}, t):
  match c:
    case Typed{ts, ds, hv}:
      S.ListOf{s, a, e <> es, u <> ts, S.MoreTypes{s, a, e, es, u, ts, d, ds, {==}}, at(s, a, A.expr_list{e <> es}, ST.st_list{ST.st_join(u, S.join_all(ts))}, t, (%Equal.sym(ST.SType, ST.st_list{S.join_all(ts)}, v, hv) : {R.eval_ok{ST.st_list{ST.st_join(u, ST.st_elem(_))}} == R.eval_ok{t} : R.CypherEval<ST.SType>}; h))}

def c_list(+e: A.CypherExpr, +es: S.Exprs(), +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ie: IH(Some{e}, s, a), ir: IH(Some{A.expr_list{es}}, s, a), h: {SEM.sx(Some{A.expr_list{e <> es}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_list{e <> es}, t):
  bind_k(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{A.expr_list{es}}, s, SEM.read_value{}, a), v => R.eval_ok{ST.st_list{ST.st_join(u, ST.st_elem(v))}}), t, S.HasType(s, a, A.expr_list{e <> es}, t), h, +u => hr => hf =>
    bind_k(SEM.sx(Some{A.expr_list{es}}, s, SEM.read_value{}, a), v => R.eval_ok{ST.st_list{ST.st_join(u, ST.st_elem(v))}}, t, S.HasType(s, a, A.expr_list{e <> es}, t), hf, +v => hv => hg =>
      list_of(e, es, s, a, u, v, t, ie(SEM.read_value{}, u, hr), invert(S.has_type{s, a, A.expr_list{es}, v}, ir(SEM.read_value{}, v, hv)), hg)))

def map_of(+k: String, +e: A.CypherExpr, +es: List<&2, A.CypherMapEntryExpr>, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, -t: ST.SType, d: S.HasType(s, a, e, u), c: Typed<s, a, S.entry_values(es), ts => ST.st_map{}, t>) -> S.HasType(s, a, A.expr_map{A.cypher_map_entry_expr{k, e} <> es}, t):
  match c:
    case Typed{ts, ds, hv}:
      S.MapOf{s, a, A.cypher_map_entry_expr{k, e} <> es, u <> ts, S.MoreTypes{s, a, e, S.entry_values(es), u, ts, d, ds, {==}}, at_eq(s, a, A.expr_map{A.cypher_map_entry_expr{k, e} <> es}, ST.st_map{}, t, hv)}

def c_map(+k: String, +e: A.CypherExpr, +es: List<&2, A.CypherMapEntryExpr>, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ie: IH(Some{e}, s, a), ir: IH(Some{A.expr_map{es}}, s, a), h: {SEM.sx(Some{A.expr_map{A.cypher_map_entry_expr{k, e} <> es}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_map{A.cypher_map_entry_expr{k, e} <> es}, t):
  first_k(SEM.sx(Some{e}, s, SEM.read_value{}, a), SEM.sx(Some{A.expr_map{es}}, s, SEM.read_value{}, a), t, S.HasType(s, a, A.expr_map{A.cypher_map_entry_expr{k, e} <> es}, t), h, u => hr => hf =>
    map_of(k, e, es, s, a, u, t, ie(SEM.read_value{}, u, hr), invert(S.has_type{s, a, A.expr_map{es}, t}, ir(SEM.read_value{}, t, hf))))

# under a local name, the parts are checked in another scope and flag
def AnyIH(m: Maybe<&2, A.CypherExpr>) -> Type:
  @+s: List<&2, ST.SVar> -> @+a: ST.SAgg -> IH(m, s, a)

def where_sound(+m: Maybe<&2, A.CypherExpr>, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ih: IH(m, s, a), h: {SEM.sx_test(SEM.sx(m, s, SEM.read_test{}, a)) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.Valid<S.are_valid{S.test_if(s, a, m)}>:
  test_k(SEM.sx(m, s, SEM.read_test{}, a), t, S.Valid<S.are_valid{S.test_if(s, a, m)}>, h, +u => hr => hb => ht =>
    test_if_close(m, s, a, u, ih(SEM.read_test{}, u, hr), hb))

def c_comprehension(+x: String, +e: A.CypherExpr, +w: Maybe<&2, A.CypherExpr>, +f: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ie: IH(Some{e}, s, a), iw: AnyIH(w), if: AnyIH(Some{f}), h: {SEM.sx(Some{A.expr_list_comprehension{x, e, w, f}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_list_comprehension{x, e, w, f}, t):
  bind_k(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sfirst(SEM.sx_test(SEM.sx(w, ST.bind(x, ST.st_elem(u), s), SEM.read_test{}, ST.local(a))), SEM.sbind(SEM.sx(Some{f}, ST.bind(x, ST.st_elem(u), s), SEM.read_value{}, ST.local(a)), v => R.eval_ok{ST.st_list{v}})), t, S.HasType(s, a, A.expr_list_comprehension{x, e, w, f}, t), h, +u => hr => h1 =>
    first_k(SEM.sx_test(SEM.sx(w, ST.bind(x, ST.st_elem(u), s), SEM.read_test{}, ST.local(a))), SEM.sbind(SEM.sx(Some{f}, ST.bind(x, ST.st_elem(u), s), SEM.read_value{}, ST.local(a)), v => R.eval_ok{ST.st_list{v}}), t, S.HasType(s, a, A.expr_list_comprehension{x, e, w, f}, t), h1, tw => hw => h2 =>
      bind_k(SEM.sx(Some{f}, ST.bind(x, ST.st_elem(u), s), SEM.read_value{}, ST.local(a)), v => R.eval_ok{ST.st_list{v}}, t, S.HasType(s, a, A.expr_list_comprehension{x, e, w, f}, t), h2, +v => hv => h3 =>
        S.Comprehension{s, a, x, e, w, f, u, v, ie(SEM.read_value{}, u, hr), where_sound(w, ST.bind(x, ST.st_elem(u), s), ST.local(a), tw, iw(ST.bind(x, ST.st_elem(u), s), ST.local(a)), hw), if(ST.bind(x, ST.st_elem(u), s), ST.local(a), SEM.read_value{}, v, hv), at(s, a, A.expr_list_comprehension{x, e, w, f}, ST.st_list{v}, t, h3)})))

def quantifier_of(-q: A.CypherQuantifierKind, +x: String, +e: A.CypherExpr, +w: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, -t: ST.SType, d: S.HasType(s, a, e, u), c: {ST.st_bool{} == t : ST.SType} & S.IsTest(ST.bind(x, ST.st_elem(u), s), ST.local(a), w)) -> S.HasType(s, a, A.expr_quantifier{q, x, e, w}, t):
  match c:
    case (ht, d2):
      S.Quantifier{s, a, q, x, e, w, u, d, d2, at_eq(s, a, A.expr_quantifier{q, x, e, w}, ST.st_bool{}, t, ht)}

def c_quantifier(-q: A.CypherQuantifierKind, +x: String, +e: A.CypherExpr, +w: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ie: IH(Some{e}, s, a), iw: AnyIH(Some{w}), h: {SEM.sx(Some{A.expr_quantifier{q, x, e, w}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_quantifier{q, x, e, w}, t):
  bind_k(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sx_test(SEM.sx(Some{w}, ST.bind(x, ST.st_elem(u), s), SEM.read_test{}, ST.local(a))), t, S.HasType(s, a, A.expr_quantifier{q, x, e, w}, t), h, +u => hr => h1 =>
    quantifier_of(q, x, e, w, s, a, u, t, ie(SEM.read_value{}, u, hr), tested(w, ST.bind(x, ST.st_elem(u), s), ST.local(a), t, iw(ST.bind(x, ST.st_elem(u), s), ST.local(a)), h1)))

def c_reduce(+y: String, +i: A.CypherExpr, +x: String, +e: A.CypherExpr, +f: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg, -t: ST.SType, ii: IH(Some{i}, s, a), ie: IH(Some{e}, s, a), if: AnyIH(Some{f}), h: {SEM.sx(Some{A.expr_reduce{y, i, x, e, f}}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_reduce{y, i, x, e, f}, t):
  bind_k(SEM.sx(Some{i}, s, SEM.read_value{}, a), v => SEM.sbind(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{f}, ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(u), s)), SEM.read_value{}, ST.local(a)), w => R.eval_ok{ST.st_join(v, w)})), t, S.HasType(s, a, A.expr_reduce{y, i, x, e, f}, t), h, +v => hv => h1 =>
    bind_k(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{f}, ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(u), s)), SEM.read_value{}, ST.local(a)), w => R.eval_ok{ST.st_join(v, w)}), t, S.HasType(s, a, A.expr_reduce{y, i, x, e, f}, t), h1, +u => hu => h2 =>
      bind_k(SEM.sx(Some{f}, ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(u), s)), SEM.read_value{}, ST.local(a)), w => R.eval_ok{ST.st_join(v, w)}, t, S.HasType(s, a, A.expr_reduce{y, i, x, e, f}, t), h2, +w => hw => h3 =>
        S.Reduce{s, a, y, i, x, e, f, v, u, w, ii(SEM.read_value{}, v, hv), ie(SEM.read_value{}, u, hu), if(ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(u), s)), ST.local(a), SEM.read_value{}, w, hw), at(s, a, A.expr_reduce{y, i, x, e, f}, ST.st_join(v, w), t, h3)})))

def c_count_star(a: ST.SAgg, -s: S.Scope(), -t: ST.SType, h: {SEM.agg_gate(a, R.eval_ok{ST.st_int{}}) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> S.HasType(s, a, A.expr_count_star{}, t):
  match a:
    case ST.sagg_allowed{}:
      S.CountStar{s, at(s, ST.sagg_allowed{}, A.expr_count_star{}, ST.st_int{}, t, h)}
    case ST.sagg_forbidden{}:
      no_error(S.HasType(s, ST.sagg_forbidden{}, A.expr_count_star{}, t), SEM.serr("InvalidAggregation"), t, h)
    case ST.sagg_inside{}:
      no_error(S.HasType(s, ST.sagg_inside{}, A.expr_count_star{}, t), SEM.serr("NestedAggregation"), t, h)

# --- Patterns ---

# a property map and an inline WHERE before the readings rs
def prefix(props: Maybe<&2, A.CypherExpr>, test: Maybe<&2, A.CypherExpr>, +all: S.Scope(), +own: S.Scope(), rs: List<&2, S.Reading>) -> List<&2, S.Reading>:
  S.value_in(all, props, S.test_in(own, test, rs))

def test_in_valid(test: Maybe<&2, A.CypherExpr>, -own: S.Scope(), -u: ST.SType, c: TestClaimM(test, own, ST.sagg_forbidden{}, u), hb: {ST.may_be_bool(u) == True{} : Bool}, -rs: List<&2, S.Reading>, d: S.Valid<S.are_valid{rs}>) -> S.Valid<S.are_valid{S.test_in(own, test, rs)}>:
  match test:
    case None{}:
      d
    case Some{e}:
      S.TestReading{own, ST.sagg_forbidden{}, e, rs, test_close(own, ST.sagg_forbidden{}, e, u, c, hb), d, {==}}

def value_in_valid(props: Maybe<&2, A.CypherExpr>, -all: S.Scope(), -u: ST.SType, c: ValueClaimM(props, all, ST.sagg_forbidden{}, u), -rs: List<&2, S.Reading>, d: S.Valid<S.are_valid{rs}>) -> S.Valid<S.are_valid{S.value_in(all, props, rs)}>:
  match props:
    case None{}:
      d
    case Some{e}:
      S.ValueReading{all, ST.sagg_forbidden{}, e, u, rs, c, d, {==}}

def element_k(+props: Maybe<&2, A.CypherExpr>, +test: Maybe<&2, A.CypherExpr>, +all: S.Scope(), +own: S.Scope(), -rest: Ans(), -t: ST.SType, -P: Type, ip: IH(props, all, ST.sagg_forbidden{}), it: IH(test, own, ST.sagg_forbidden{}), h: {SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, own, SEM.read_test{}, ST.sagg_forbidden{}), rest) == R.eval_ok{t} : R.CypherEval<ST.SType>}, k: @hr: {rest == R.eval_ok{t} : R.CypherEval<ST.SType>} -> @f: (@-rs: List<&2, S.Reading> -> S.Valid<S.are_valid{rs}> -> S.Valid<S.are_valid{prefix(props, test, all, own, rs)}>) -> P) -> P:
  first_k(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sfirst(SEM.sx_test(SEM.sx(test, own, SEM.read_test{}, ST.sagg_forbidden{})), rest), t, P, h, +u => hu => h1 =>
    first_k(SEM.sx_test(SEM.sx(test, own, SEM.read_test{}, ST.sagg_forbidden{})), rest, t, P, h1, v => hv => h2 =>
      test_k(SEM.sx(test, own, SEM.read_test{}, ST.sagg_forbidden{}), v, P, hv, +w => hw => hb => _ =>
        k(h2, rs => d => value_in_valid(props, all, u, ip(SEM.read_value{}, u, hu), S.test_in(own, test, rs), test_in_valid(test, own, w, it(SEM.read_test{}, w, hw), hb, rs, d))))))

# the readings of a pattern's rest, and then of all of it
def within_map(-t: ST.SType, -rs: List<&2, S.Reading>, -qs: List<&2, S.Reading>, f: S.Valid<S.are_valid{rs}> -> S.Valid<S.are_valid{qs}>, c: {ST.st_bool{} == t : ST.SType} & S.Valid<S.are_valid{rs}>) -> {ST.st_bool{} == t : ST.SType} & S.Valid<S.are_valid{qs}>:
  match c:
    case (h, d):
      (h, f(d))

def comprehension_map(-B: Type, -rs: List<&2, S.Reading>, -qs: List<&2, S.Reading>, f: S.Valid<S.are_valid{rs}> -> S.Valid<S.are_valid{qs}>, c: S.Valid<S.are_valid{rs}> & B) -> S.Valid<S.are_valid{qs}> & B:
  match c:
    case (d, b):
      (f(d), b)

def pattern_of(+ps: List<&2, A.CypherPatternPart>, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, hb: {ST.bound_in(ST.bind_parts(ps, Nil{}), s) == True{} : Bool}, c: WithinClaim(A.cypher_pattern{ps}, ST.bind_parts(ps, s), s, t)) -> {ST.st_bool{} == t : ST.SType} & S.IsTest(s, a, A.expr_pattern{A.cypher_pattern{ps}}):
  match c:
    case (h, d):
      (h, S.TestPattern{s, a, A.cypher_pattern{ps}, hb, d, {==}})

# a pattern that is tested: its parts are sound where its names are bound
def bound_pattern(bound: Bool, +ps: List<&2, A.CypherPatternPart>, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, -inner: Ans(), hb: {ST.bound_in(ST.bind_parts(ps, Nil{}), s) == bound : Bool}, h: {SEM.sx_bound(bound, inner) == R.eval_ok{t} : R.CypherEval<ST.SType>}, k: @hi: {inner == R.eval_ok{t} : R.CypherEval<ST.SType>} -> WithinClaim(A.cypher_pattern{ps}, ST.bind_parts(ps, s), s, t)) -> {ST.st_bool{} == t : ST.SType} & S.IsTest(s, a, A.expr_pattern{A.cypher_pattern{ps}}):
  match bound:
    case False{}:
      no_error({ST.st_bool{} == t : ST.SType} & S.IsTest(s, a, A.expr_pattern{A.cypher_pattern{ps}}), SEM.serr("UndefinedVariable"), t, h)
    case True{}:
      pattern_of(ps, s, a, t, hb, k(h))

def c_pattern(read: SEM.SRead, +ps: List<&2, A.CypherPatternPart>, +s: S.Scope(), -a: ST.SAgg, -t: ST.SType, -inner: Ans(), h: {SEM.sx_tested(read, s, A.expr_pattern{A.cypher_pattern{ps}}, inner) == R.eval_ok{t} : R.CypherEval<ST.SType>}, k: @hi: {inner == R.eval_ok{t} : R.CypherEval<ST.SType>} -> WithinClaim(A.cypher_pattern{ps}, SEM.sx_names(read, A.expr_pattern{A.cypher_pattern{ps}}, s), SEM.sx_outside(read, s), t)) -> Claim(Some{A.expr_pattern{A.cypher_pattern{ps}}}, s, read, a, t):
  match read:
    case SEM.read_value{}:
      no_error(Claim(Some{A.expr_pattern{A.cypher_pattern{ps}}}, s, SEM.read_value{}, a, t), SEM.serr("UnexpectedSyntax"), t, h)
    case SEM.read_test{}:
      Inr{bound_pattern(ST.bound_in(ST.bind_parts(ps, Nil{}), s), ps, s, a, t, inner, {==}, h, k)}
    case SEM.read_args{_}:
      Unit{}
    case SEM.read_within{_}:
      k(h)

def exists_of(+ps: List<&2, A.CypherPatternPart>, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, c: WithinClaim(A.cypher_pattern{ps}, ST.bind_parts(ps, s), s, t)) -> S.HasType(s, a, A.expr_exists{A.cypher_pattern{ps}}, t):
  match c:
    case (h, d):
      S.Exists{s, a, A.cypher_pattern{ps}, d, at_eq(s, a, A.expr_exists{A.cypher_pattern{ps}}, ST.st_bool{}, t, h)}

def c_exists(read: SEM.SRead, +ps: List<&2, A.CypherPatternPart>, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, c: WithinClaim(A.cypher_pattern{ps}, SEM.sx_names(read, A.expr_exists{A.cypher_pattern{ps}}, s), SEM.sx_outside(read, s), t)) -> Claim(Some{A.expr_exists{A.cypher_pattern{ps}}}, s, read, a, t):
  match read:
    case SEM.read_value{}:
      exists_of(ps, s, a, t, c)
    case SEM.read_test{}:
      Inl{exists_of(ps, s, a, t, c)}
    case SEM.read_args{_}:
      Unit{}
    case SEM.read_within{_}:
      c

def matched_of(+x: String, +ps: List<&2, A.CypherPatternPart>, +w: Maybe<&2, A.CypherExpr>, +e: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, c: ComprehensionClaim(A.cypher_pattern{ps}, w, e, ST.bind_parts(ps, s), s, a, t)) -> S.HasType(s, a, A.expr_pattern_comprehension{x, A.cypher_pattern{ps}, w, e}, t):
  match c:
    case (d1, (d2, Projected{u, h, d3})):
      S.PatternComprehension{s, a, x, A.cypher_pattern{ps}, w, e, u, d1, d2, d3, at_eq(s, a, A.expr_pattern_comprehension{x, A.cypher_pattern{ps}, w, e}, ST.st_list{u}, t, h)}

def c_matched(read: SEM.SRead, +x: String, +ps: List<&2, A.CypherPatternPart>, +w: Maybe<&2, A.CypherExpr>, +e: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, c: ComprehensionClaim(A.cypher_pattern{ps}, w, e, SEM.sx_names(read, A.expr_pattern_comprehension{x, A.cypher_pattern{ps}, w, e}, s), SEM.sx_outside(read, s), a, t)) -> Claim(Some{A.expr_pattern_comprehension{x, A.cypher_pattern{ps}, w, e}}, s, read, a, t):
  match read:
    case SEM.read_value{}:
      matched_of(x, ps, w, e, s, a, t, c)
    case SEM.read_test{}:
      Inl{matched_of(x, ps, w, e, s, a, t, c)}
    case SEM.read_args{_}:
      Unit{}
    case SEM.read_within{_}:
      c

# a pattern comprehension's WHERE and projection, once its pattern is done
def c_matched_end(+w: Maybe<&2, A.CypherExpr>, +e: A.CypherExpr, +s: S.Scope(), -o: S.Scope(), +a: ST.SAgg, -t: ST.SType, iw: AnyIH(w), ie: AnyIH(Some{e}), h: {SEM.sfirst(SEM.sx_test(SEM.sx(w, s, SEM.read_test{}, ST.sagg_forbidden{})), SEM.sbind(SEM.sx(Some{e}, s, SEM.read_value{}, ST.local(a)), u => R.eval_ok{ST.st_list{u}})) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> ComprehensionClaim(A.cypher_pattern{Nil{}}, w, e, s, o, a, t):
  first_k(SEM.sx_test(SEM.sx(w, s, SEM.read_test{}, ST.sagg_forbidden{})), SEM.sbind(SEM.sx(Some{e}, s, SEM.read_value{}, ST.local(a)), u => R.eval_ok{ST.st_list{u}}), t, ComprehensionClaim(A.cypher_pattern{Nil{}}, w, e, s, o, a, t), h, +v => hv => h1 =>
    bind_k(SEM.sx(Some{e}, s, SEM.read_value{}, ST.local(a)), u => R.eval_ok{ST.st_list{u}}, t, ComprehensionClaim(A.cypher_pattern{Nil{}}, w, e, s, o, a, t), h1, +u => hu => h2 =>
      (no_readings(), (where_sound(w, s, ST.sagg_forbidden{}, v, iw(s, ST.sagg_forbidden{}), hv), Projected{u, ok_inj(ST.st_list{u}, t, h2), ie(s, ST.local(a), SEM.read_value{}, u, hu)}))))

# --- Soundness ------------------------------------------------------------------------------

# (no expression is null)
def nothing_sound(-s: S.Scope(), read: SEM.SRead, -a: ST.SAgg, -t: ST.SType, h: {R.eval_ok{ST.st_null{}} == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> Claim(None{}, s, read, a, t):
  match read:
    case SEM.read_value{}:
      ok_inj(ST.st_null{}, t, h)
    case SEM.read_test{}:
      Unit{}
    case SEM.read_args{_}:
      Unit{}
    case SEM.read_within{_}:
      Unit{}

def sound(m: Maybe<&2, A.CypherExpr>, +s: S.Scope(), +read: SEM.SRead, +a: ST.SAgg, -t: ST.SType, h: {SEM.sx(m, s, read, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> Claim(m, s, read, a, t):
  match m:
    case None{}:
      nothing_sound(s, read, a, t, h)
    case Some{e}:
      match e:
        case A.expr_literal{v}:
          lift(read, s, a, A.expr_literal{v}, t, S.Literal{s, a, v, at(s, a, A.expr_literal{v}, ST.type_of(v), t, h)}, Unit{})
        case A.expr_variable{+x}:
          lift(read, s, a, A.expr_variable{x}, t, typed_k(ST.scope_get(x, s), SEM.serr("UndefinedVariable"), t, S.HasType(s, a, A.expr_variable{x}, t), h, hx => S.Variable{s, a, x, t, hx, {==}}), Unit{})
        case A.expr_parameter{x}:
          lift(read, s, a, A.expr_parameter{x}, t, S.Parameter{s, a, x, at(s, a, A.expr_parameter{x}, ST.st_any{}, t, h)}, Unit{})
        case A.expr_property{+b, +k}:
          lift(read, s, a, A.expr_property{b, k}, t, c_property(b, k, s, a, t, +rd => u => q => sound(Some{b}, s, rd, a, u, q), h), Unit{})
        case A.expr_label_test{+b, +k}:
          lift(read, s, a, A.expr_label_test{b, k}, t, c_label(b, k, s, a, t, +rd => u => q => sound(Some{b}, s, rd, a, u, q), h), Unit{})
        case A.expr_index{+b, +i}:
          lift(read, s, a, A.expr_index{b, i}, t, c_index(b, i, s, a, t, +rd => u => q => sound(Some{b}, s, rd, a, u, q), +rd => u => q => sound(Some{i}, s, rd, a, u, q), h), Unit{})
        case A.expr_slice{+b, +i, +k, +by}:
          lift(read, s, a, A.expr_slice{b, i, k, by}, t, c_slice(b, i, k, by, s, a, t, +rd => u => q => sound(Some{b}, s, rd, a, u, q), +rd => u => q => sound(i, s, rd, a, u, q), +rd => u => q => sound(k, s, rd, a, u, q), +rd => u => q => sound(by, s, rd, a, u, q), h), Unit{})
        case A.expr_unary{+op, +x}:
          lift(read, s, a, A.expr_unary{op, x}, t, c_unary(op, x, s, read, a, t, +rd => u => q => sound(Some{x}, s, rd, a, u, q), h), Unit{})
        case A.expr_binary{+op, +x, +y}:
          lift(read, s, a, A.expr_binary{op, x, y}, t, c_binary(op, x, y, s, a, t, +rd => u => q => sound(Some{x}, s, rd, a, u, q), +rd => u => q => sound(Some{y}, s, rd, a, u, q), h), Unit{})
        case A.expr_function{+name, Nil{}, +d}:
          c_call(read, name, Nil{}, d, s, a, t, _ => _ => R.eval_ok{ST.st_null{}}, test => b => u => q => no_arguments(test, s, b, u, q), h)
        case A.expr_function{+name, +x <> +rest, +d}:
          c_call(read, name, x <> rest, d, s, a, t, test => b => arguments(x, name, rest, d, s, test, b),
            +test => +b => u => q => arguments_sound(test, x, name, rest, d, s, b, u, +rd => v => g => sound(Some{x}, s, rd, b, v, g), +rd => v => g => sound(Some{A.expr_function{name, rest, d}}, s, rd, b, v, g), q), h)
        case A.expr_case{+input, Nil{}, +other}:
          lift(read, s, a, A.expr_case{input, Nil{}, other}, t, c_case_end(input, other, s, a, t, +rd => u => q => sound(input, s, rd, a, u, q), +rd => u => q => sound(other, s, rd, a, u, q), h), Unit{})
        case A.expr_case{+input, A.cypher_case_branch{+c, +w, +x} <> +rest, +other}:
          lift(read, s, a, A.expr_case{input, A.cypher_case_branch{c, w, x} <> rest, other}, t, c_case_when(input, c, w, x, rest, other, s, a, t, +rd => u => q => sound(c, s, rd, a, u, q), +rd => u => q => sound(Some{w}, s, rd, a, u, q), +rd => u => q => sound(Some{x}, s, rd, a, u, q), +rd => u => q => sound(Some{A.expr_case{input, rest, other}}, s, rd, a, u, q), h), Unit{})
        case A.expr_list{Nil{}}:
          lift(read, s, a, A.expr_list{Nil{}}, t, S.ListOf{s, a, Nil{}, Nil{}, S.NoTypes{s, a, {==}}, at(s, a, A.expr_list{Nil{}}, ST.st_list{ST.st_null{}}, t, h)}, Unit{})
        case A.expr_list{+x <> +rest}:
          lift(read, s, a, A.expr_list{x <> rest}, t, c_list(x, rest, s, a, t, +rd => u => q => sound(Some{x}, s, rd, a, u, q), +rd => u => q => sound(Some{A.expr_list{rest}}, s, rd, a, u, q), h), Unit{})
        case A.expr_map{Nil{}}:
          lift(read, s, a, A.expr_map{Nil{}}, t, S.MapOf{s, a, Nil{}, Nil{}, S.NoTypes{s, a, {==}}, at(s, a, A.expr_map{Nil{}}, ST.st_map{}, t, h)}, Unit{})
        case A.expr_map{A.cypher_map_entry_expr{+k, +x} <> +rest}:
          lift(read, s, a, A.expr_map{A.cypher_map_entry_expr{k, x} <> rest}, t, c_map(k, x, rest, s, a, t, +rd => u => q => sound(Some{x}, s, rd, a, u, q), +rd => u => q => sound(Some{A.expr_map{rest}}, s, rd, a, u, q), h), Unit{})
        case A.expr_list_comprehension{+x, +l, +w, +f}:
          lift(read, s, a, A.expr_list_comprehension{x, l, w, f}, t, c_comprehension(x, l, w, f, s, a, t, +rd => u => q => sound(Some{l}, s, rd, a, u, q), +s1 => +a1 => +rd => u => q => sound(w, s1, rd, a1, u, q), +s1 => +a1 => +rd => u => q => sound(Some{f}, s1, rd, a1, u, q), h), Unit{})
        case A.expr_quantifier{q, +x, +l, +w}:
          lift(read, s, a, A.expr_quantifier{q, x, l, w}, t, c_quantifier(q, x, l, w, s, a, t, +rd => u => q => sound(Some{l}, s, rd, a, u, q), +s1 => +a1 => +rd => u => q => sound(Some{w}, s1, rd, a1, u, q), h), Unit{})
        case A.expr_reduce{+y, +i, +x, +l, +f}:
          lift(read, s, a, A.expr_reduce{y, i, x, l, f}, t, c_reduce(y, i, x, l, f, s, a, t, +rd => u => q => sound(Some{i}, s, rd, a, u, q), +rd => u => q => sound(Some{l}, s, rd, a, u, q), +s1 => +a1 => +rd => u => q => sound(Some{f}, s1, rd, a1, u, q), h), Unit{})
        case A.expr_count_star{}:
          lift(read, s, a, A.expr_count_star{}, t, c_count_star(a, s, t, h), Unit{})
        case A.expr_exists_subquery{q}:
          lift(read, s, a, A.expr_exists_subquery{q}, t, S.ExistsQuery{s, a, q, at(s, a, A.expr_exists_subquery{q}, ST.st_bool{}, t, h)}, Unit{})
        case A.expr_count_subquery{q}:
          lift(read, s, a, A.expr_count_subquery{q}, t, S.CountQuery{s, a, q, at(s, a, A.expr_count_subquery{q}, ST.st_int{}, t, h)}, Unit{})
        case A.expr_star{}:
          no_error(Claim(Some{A.expr_star{}}, s, read, a, t), SEM.serr("UnexpectedSyntax"), t, h)
        case A.expr_all{}:
          no_error(Claim(Some{A.expr_all{}}, s, read, a, t), SEM.serr("UnexpectedSyntax"), t, h)
        case A.expr_pattern{A.cypher_pattern{Nil{}}}:
          +all = SEM.sx_names(read, A.expr_pattern{A.cypher_pattern{Nil{}}}, s)
          +out = SEM.sx_outside(read, s)
          c_pattern(read, Nil{}, s, a, t, R.eval_ok{ST.st_bool{}}, h, g => (ok_inj(ST.st_bool{}, t, g), no_readings()))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_pattern(read, A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps, s, a, t, SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a)), h, g => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g, g1 => k1 => within_map(t, S.parts_readings(ps, all, out), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(ps, all, out)), d => k1(S.parts_readings(ps, all, out), d), sound(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a, t, g1))))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_pattern(read, A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, s, a, t, SEM.sx_element(SEM.sx(rprops, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a))), h, g => element_k(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a)), t, WithinClaim(A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(rprops, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(rtest, ST.bind_maybe(r, ST.st_rel{}, all), rd, ST.sagg_forbidden{}, u, q), g, g1 => k1 => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g1, g2 => k2 => within_map(t, S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps, all, out), S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, all, out), d => k1(S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps, all, out)), k2(S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps, all, out), d)), sound(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a, t, g2)))))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_pattern{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_pattern(read, A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps, s, a, t, SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a)), h, g => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g, g1 => k1 => within_map(t, S.parts_readings(ps, all, out), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(ps, all, out)), d => k1(S.parts_readings(ps, all, out), d), sound(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a, t, g1))))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_pattern{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_pattern(read, A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, s, a, t, SEM.sx_element(SEM.sx(rprops, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a))), h, g => element_k(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a)), t, WithinClaim(A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(rprops, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(rtest, ST.bind_maybe(r, ST.st_rel{}, all), rd, ST.sagg_forbidden{}, u, q), g, g1 => k1 => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g1, g2 => k2 => within_map(t, S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps, all, out), S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, all, out), d => k1(S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps, all, out)), k2(S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps, all, out), d)), sound(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a, t, g2)))))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_pattern(read, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps, s, a, t, SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a)), h, g => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g, g1 => k1 => within_map(t, S.parts_readings(ps, all, out), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(ps, all, out)), d => k1(S.parts_readings(ps, all, out), d), sound(Some{A.expr_pattern{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a, t, g1))))
        case A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_pattern(read, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, s, a, t, SEM.sx_element(SEM.sx(rprops, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(rtest, ST.bind_maybe(r, ST.st_rel{}, all), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a))), h, g => element_k(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a)), t, WithinClaim(A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(rprops, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(rtest, ST.bind_maybe(r, ST.st_rel{}, all), rd, ST.sagg_forbidden{}, u, q), g, g1 => k1 => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g1, g2 => k2 => within_map(t, S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps, all, out), S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, all, out), d => k1(S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps, all, out)), k2(S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps, all, out), d)), sound(Some{A.expr_pattern{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a, t, g2)))))
        case A.expr_exists{A.cypher_pattern{Nil{}}}:
          +all = SEM.sx_names(read, A.expr_exists{A.cypher_pattern{Nil{}}}, s)
          +out = SEM.sx_outside(read, s)
          c_exists(read, Nil{}, s, a, t, (ok_inj(ST.st_bool{}, t, h), no_readings()))
        case A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_exists(read, A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps, s, a, t, element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => within_map(t, S.parts_readings(ps, all, out), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(ps, all, out)), d => k1(S.parts_readings(ps, all, out), d), sound(Some{A.expr_exists{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a, t, g1))))
        case A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_exists(read, A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, s, a, t, element_k(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a)), t, WithinClaim(A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(rprops, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(rtest, ST.bind_maybe(r, ST.st_rel{}, all), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g1, g2 => k2 => within_map(t, S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps, all, out), S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, all, out), d => k1(S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps, all, out)), k2(S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps, all, out), d)), sound(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a, t, g2)))))
        case A.expr_exists{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_exists{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_exists(read, A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps, s, a, t, element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => within_map(t, S.parts_readings(ps, all, out), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(ps, all, out)), d => k1(S.parts_readings(ps, all, out), d), sound(Some{A.expr_exists{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a, t, g1))))
        case A.expr_exists{A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_exists{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_exists(read, A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, s, a, t, element_k(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a)), t, WithinClaim(A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(rprops, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(rtest, ST.bind_maybe(r, ST.st_rel{}, all), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g1, g2 => k2 => within_map(t, S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps, all, out), S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, all, out), d => k1(S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps, all, out)), k2(S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps, all, out), d)), sound(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a, t, g2)))))
        case A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_exists(read, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps, s, a, t, element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_exists{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => within_map(t, S.parts_readings(ps, all, out), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(ps, all, out)), d => k1(S.parts_readings(ps, all, out), d), sound(Some{A.expr_exists{A.cypher_pattern{ps}}}, all, SEM.read_within{out}, a, t, g1))))
        case A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps}}:
          +all = SEM.sx_names(read, A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}}, s)
          +out = SEM.sx_outside(read, s)
          c_exists(read, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, s, a, t, element_k(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a)), t, WithinClaim(A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(rprops, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(rtest, ST.bind_maybe(r, ST.st_rel{}, all), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a), t, WithinClaim(A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, all, out, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g1, g2 => k2 => within_map(t, S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps, all, out), S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, all, out), d => k1(S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps, all, out)), k2(S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps, all, out), d)), sound(Some{A.expr_exists{A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}}}, all, SEM.read_within{out}, a, t, g2)))))
        case A.expr_pattern_comprehension{+v, A.cypher_pattern{Nil{}}, +c, +f}:
          +all = SEM.sx_names(read, A.expr_pattern_comprehension{v, A.cypher_pattern{Nil{}}, c, f}, s)
          +out = SEM.sx_outside(read, s)
          c_matched(read, v, Nil{}, c, f, s, a, t, c_matched_end(c, f, all, out, a, t, +s1 => +a1 => +rd => u => q => sound(c, s1, rd, a1, u, q), +s1 => +a1 => +rd => u => q => sound(Some{f}, s1, rd, a1, u, q), h))
        case A.expr_pattern_comprehension{+v, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps}, +c, +f}:
          +all = SEM.sx_names(read, A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, c, f}, s)
          +out = SEM.sx_outside(read, s)
          c_matched(read, v, A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps, c, f, s, a, t, element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{ps}, c, f}}, all, SEM.read_within{out}, a), t, ComprehensionClaim(A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, c, f, all, out, a, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => comprehension_map(S.Valid<S.are_valid{S.test_if(all, ST.sagg_forbidden{}, c)}> & Projected<all, ST.local(a), f, t>, S.parts_readings(ps, all, out), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(ps, all, out)), d => k1(S.parts_readings(ps, all, out), d), sound(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{ps}, c, f}}, all, SEM.read_within{out}, a, t, g1))))
        case A.expr_pattern_comprehension{+v, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps}, +c, +f}:
          +all = SEM.sx_names(read, A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, c, f}, s)
          +out = SEM.sx_outside(read, s)
          c_matched(read, v, A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, c, f, s, a, t, element_k(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}, c, f}}, all, SEM.read_within{out}, a)), t, ComprehensionClaim(A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, c, f, all, out, a, t), +rd => u => q => sound(rprops, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(rtest, ST.bind_maybe(r, ST.st_rel{}, all), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}, c, f}}, all, SEM.read_within{out}, a), t, ComprehensionClaim(A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, c, f, all, out, a, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g1, g2 => k2 => comprehension_map(S.Valid<S.are_valid{S.test_if(all, ST.sagg_forbidden{}, c)}> & Projected<all, ST.local(a), f, t>, S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps, all, out), S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, all, out), d => k1(S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps, all, out)), k2(S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps, all, out), d)), sound(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps}, c, f}}, all, SEM.read_within{out}, a, t, g2)))))
        case A.expr_pattern_comprehension{+v, A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps}, +c, +f}:
          +all = SEM.sx_names(read, A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, c, f}, s)
          +out = SEM.sx_outside(read, s)
          c_matched(read, v, A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps, c, f, s, a, t, element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{ps}, c, f}}, all, SEM.read_within{out}, a), t, ComprehensionClaim(A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, c, f, all, out, a, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => comprehension_map(S.Valid<S.are_valid{S.test_if(all, ST.sagg_forbidden{}, c)}> & Projected<all, ST.local(a), f, t>, S.parts_readings(ps, all, out), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(ps, all, out)), d => k1(S.parts_readings(ps, all, out), d), sound(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{ps}, c, f}}, all, SEM.read_within{out}, a, t, g1))))
        case A.expr_pattern_comprehension{+v, A.cypher_pattern{A.pattern_part_named{+kv, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps}, +c, +f}:
          +all = SEM.sx_names(read, A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, c, f}, s)
          +out = SEM.sx_outside(read, s)
          c_matched(read, v, A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, c, f, s, a, t, element_k(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}, c, f}}, all, SEM.read_within{out}, a)), t, ComprehensionClaim(A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, c, f, all, out, a, t), +rd => u => q => sound(rprops, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(rtest, ST.bind_maybe(r, ST.st_rel{}, all), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}, c, f}}, all, SEM.read_within{out}, a), t, ComprehensionClaim(A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, c, f, all, out, a, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g1, g2 => k2 => comprehension_map(S.Valid<S.are_valid{S.test_if(all, ST.sagg_forbidden{}, c)}> & Projected<all, ST.local(a), f, t>, S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps, all, out), S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, all, out), d => k1(S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps, all, out)), k2(S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps, all, out), d)), sound(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps}, c, f}}, all, SEM.read_within{out}, a, t, g2)))))
        case A.expr_pattern_comprehension{+v, A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps}, +c, +f}:
          +all = SEM.sx_names(read, A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, c, f}, s)
          +out = SEM.sx_outside(read, s)
          c_matched(read, v, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps, c, f, s, a, t, element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{ps}, c, f}}, all, SEM.read_within{out}, a), t, ComprehensionClaim(A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps}, c, f, all, out, a, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => comprehension_map(S.Valid<S.are_valid{S.test_if(all, ST.sagg_forbidden{}, c)}> & Projected<all, ST.local(a), f, t>, S.parts_readings(ps, all, out), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(ps, all, out)), d => k1(S.parts_readings(ps, all, out), d), sound(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{ps}, c, f}}, all, SEM.read_within{out}, a, t, g1))))
        case A.expr_pattern_comprehension{+v, A.cypher_pattern{A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps}, +c, +f}:
          +all = SEM.sx_names(read, A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, c, f}, s)
          +out = SEM.sx_outside(read, s)
          c_matched(read, v, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, c, f, s, a, t, element_k(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), SEM.sx(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}, c, f}}, all, SEM.read_within{out}, a)), t, ComprehensionClaim(A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, c, f, all, out, a, t), +rd => u => q => sound(rprops, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(rtest, ST.bind_maybe(r, ST.st_rel{}, all), rd, ST.sagg_forbidden{}, u, q), h, g1 => k1 => element_k(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), SEM.sx(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}, c, f}}, all, SEM.read_within{out}, a), t, ComprehensionClaim(A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps}, c, f, all, out, a, t), +rd => u => q => sound(props, all, rd, ST.sagg_forbidden{}, u, q), +rd => u => q => sound(test, ST.bind_maybe(x, ST.st_node{}, out), rd, ST.sagg_forbidden{}, u, q), g1, g2 => k2 => comprehension_map(S.Valid<S.are_valid{S.test_if(all, ST.sagg_forbidden{}, c)}> & Projected<all, ST.local(a), f, t>, S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps, all, out), S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps, all, out), d => k1(S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps, all, out)), k2(S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps, all, out), d)), sound(Some{A.expr_pattern_comprehension{v, A.cypher_pattern{A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps}, c, f}}, all, SEM.read_within{out}, a, t, g2)))))

def when_false(b: Bool) -> Type:
  match b:
    case True{}:
      Empty
    case False{}:
      Unit

def no_bool(-P: Type, h: {False{} == True{} : Bool}) -> P:
  Empty.absurd(P, (%h : when_false(_); Unit{}))

# --- Answers of valid parts ------------------------------------------------------------------

def bind_ok(-r: Ans(), -f: ST.SType -> R.CypherEval<ST.SType>, -u: ST.SType, -t: ST.SType, h: {r == R.eval_ok{u} : R.CypherEval<ST.SType>}, g: {f(u) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> {SEM.sbind(r, f) == R.eval_ok{t} : R.CypherEval<ST.SType>}:
  %Equal.sym(R.CypherEval<ST.SType>, r, R.eval_ok{u}, h) : {SEM.sbind(_, f) == R.eval_ok{t} : R.CypherEval<ST.SType>}
  g

def first_ok(-r: Ans(), -f: Ans(), -u: ST.SType, h: {r == R.eval_ok{u} : R.CypherEval<ST.SType>}) -> {SEM.sfirst(r, f) == f : R.CypherEval<ST.SType>}:
  %Equal.sym(R.CypherEval<ST.SType>, r, R.eval_ok{u}, h) : {SEM.sfirst(_, f) == f : R.CypherEval<ST.SType>}
  {==}

# a first one that is ok, then a second that is
def then_ok(-r: Ans(), -f: Ans(), -u: ST.SType, -t: ST.SType, h: {r == R.eval_ok{u} : R.CypherEval<ST.SType>}, g: {f == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> {SEM.sfirst(r, f) == R.eval_ok{t} : R.CypherEval<ST.SType>}:
  Equal.trans(R.CypherEval<ST.SType>, SEM.sfirst(r, f), f, R.eval_ok{t}, first_ok(r, f, u, h), g)

def typed_ok(-m: Maybe<&2, ST.SType>, -e: R.CypherRuntimeError, -t: ST.SType, h: {m == Some{t} : Maybe<&2, ST.SType>}) -> {SEM.typed(m, e) == R.eval_ok{t} : R.CypherEval<ST.SType>}:
  %Equal.sym(Maybe<&2, ST.SType>, m, Some{t}, h) : {SEM.typed(_, e) == R.eval_ok{t} : R.CypherEval<ST.SType>}
  {==}

def test_ok(-r: Ans(), -u: ST.SType, h: {r == R.eval_ok{u} : R.CypherEval<ST.SType>}, hb: {ST.may_be_bool(u) == True{} : Bool}) -> {SEM.sx_test(r) == R.eval_ok{ST.st_bool{}} : R.CypherEval<ST.SType>}:
  %Equal.sym(R.CypherEval<ST.SType>, r, R.eval_ok{u}, h) : {SEM.sx_test(_) == R.eval_ok{ST.st_bool{}} : R.CypherEval<ST.SType>}
  %Equal.sym(Bool, ST.may_be_bool(u), True{}, hb) : {Bool.pick(R.CypherEval<ST.SType>, _, R.eval_ok{ST.st_bool{}}, R.eval_error{SEM.serr("InvalidArgumentType")}) == R.eval_ok{ST.st_bool{}} : R.CypherEval<ST.SType>}
  {==}

# --- What completeness says of each judgment --------------------------------------------------

def ValueMet(s: S.Scope(), a: ST.SAgg, e: A.CypherExpr, t: ST.SType) -> Data:
  +Sigma<{SEM.sx(Some{e}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}, _ => {SEM.sx(Some{e}, s, SEM.read_test{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}>

def TestMet(s: S.Scope(), a: ST.SAgg, e: A.CypherExpr) -> Data:
  {SEM.sx_test(SEM.sx(Some{e}, s, SEM.read_test{}, a)) == R.eval_ok{ST.st_bool{}} : R.CypherEval<ST.SType>}

type MoreMet<-s: S.Scope(), -a: ST.SAgg, -e: A.CypherExpr, -es: S.Exprs(), -ts: S.Types()> is Data:
  MoreMet{-t: ST.SType, -us: S.Types(), h: {t <> us == ts : List<&2, ST.SType>}, v: ValueMet(s, a, e, t), r: TypesMet(es, s, a, us)}

def TypesMet(es: S.Exprs(), s: S.Scope(), a: ST.SAgg, ts: S.Types()) -> Data:
  match es:
    case Nil{}:
      {Nil{} == ts : List<&2, ST.SType>}
    case e <> rest:
      MoreMet<s, a, e, rest, ts>

type SomeValue<-s: S.Scope(), -a: ST.SAgg, -e: A.CypherExpr> is Data:
  SomeValue{-t: ST.SType, v: ValueMet(s, a, e, t)}

def ReadingMet(r: S.Reading) -> Data:
  match r:
    case S.as_value{s, a, e}:
      SomeValue<s, a, e>
    case S.as_test{s, a, e}:
      TestMet(s, a, e)

def ReadingsMet(rs: List<&2, S.Reading>) -> Data:
  match rs:
    case Nil{}:
      Unit
    case r <> rest:
      +Sigma<ReadingMet(r), _ => ReadingsMet(rest)>

def Met(j: S.Judgment) -> Data:
  match j:
    case S.has_type{s, a, e, t}:
      ValueMet(s, a, e, t)
    case S.is_test{s, a, e}:
      TestMet(s, a, e)
    case S.have_types{s, a, es, ts}:
      TypesMet(es, s, a, ts)
    case S.are_valid{rs}:
      ReadingsMet(rs)

# an expression whose check is the same for a value and for a truth
def same(-s: S.Scope(), -a: ST.SAgg, -e: A.CypherExpr, -t: ST.SType, +h: {SEM.sx(Some{e}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}, hs: {SEM.sx(Some{e}, s, SEM.read_value{}, a) == SEM.sx(Some{e}, s, SEM.read_test{}, a) : R.CypherEval<ST.SType>}) -> ValueMet(s, a, e, t):
  (h, (%hs : {_ == R.eval_ok{t} : R.CypherEval<ST.SType>}; h))

def read(-s: S.Scope(), -a: ST.SAgg, -e: A.CypherExpr, -t: ST.SType, c: ValueMet(s, a, e, t)) -> {SEM.sx(Some{e}, s, SEM.read_value{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}:
  match c:
    case (h, _):
      h

def read_tested(-s: S.Scope(), -a: ST.SAgg, -e: A.CypherExpr, -t: ST.SType, c: ValueMet(s, a, e, t)) -> {SEM.sx(Some{e}, s, SEM.read_test{}, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}:
  match c:
    case (_, h):
      h

# --- Completeness, a rule at a time --------------------------------------------------------------

def m_property(-b: A.CypherExpr, -k: String, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, -t: ST.SType, c: ValueMet(s, a, b, u), h: {ST.property_type(u) == Some{t} : Maybe<&2, ST.SType>}) -> ValueMet(s, a, A.expr_property{b, k}, t):
  same(s, a, A.expr_property{b, k}, t, bind_ok(SEM.sx(Some{b}, s, SEM.read_value{}, a), w => SEM.typed(ST.property_type(w), SEM.property_error(w)), u, t, read(s, a, b, u, c), typed_ok(ST.property_type(u), SEM.property_error(u), t, h)), {==})

def m_label(-b: A.CypherExpr, -k: String, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, c: ValueMet(s, a, b, u)) -> ValueMet(s, a, A.expr_label_test{b, k}, ST.st_bool{}):
  same(s, a, A.expr_label_test{b, k}, ST.st_bool{}, first_ok(SEM.sx(Some{b}, s, SEM.read_value{}, a), R.eval_ok{ST.st_bool{}}, u, read(s, a, b, u, c)), {==})

def m_index(-b: A.CypherExpr, -i: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, -w: ST.SType, -t: ST.SType, c: ValueMet(s, a, b, u), d: ValueMet(s, a, i, w), h: {ST.index_type(u) == Some{t} : Maybe<&2, ST.SType>}) -> ValueMet(s, a, A.expr_index{b, i}, t):
  same(s, a, A.expr_index{b, i}, t, bind_ok(SEM.sx(Some{b}, s, SEM.read_value{}, a), v => SEM.sfirst(SEM.sx(Some{i}, s, SEM.read_value{}, a), SEM.typed(ST.index_type(v), SEM.terr("InvalidArgumentType"))), u, t, read(s, a, b, u, c),
    then_ok(SEM.sx(Some{i}, s, SEM.read_value{}, a), SEM.typed(ST.index_type(u), SEM.terr("InvalidArgumentType")), w, t, read(s, a, i, w, d), typed_ok(ST.index_type(u), SEM.terr("InvalidArgumentType"), t, h))), {==})

# an optional part, then the rest, of parts that are met
type OptMet<-m: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, -es: S.Exprs()> is Data:
  OptMet{-u: ST.SType, -us: S.Types(), h: {SEM.sx(m, s, SEM.read_value{}, a) == R.eval_ok{u} : R.CypherEval<ST.SType>}, r: TypesMet(es, s, a, us)}

def opt_met(m: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, -es: S.Exprs(), -ts: S.Types(), c: TypesMet(S.opt(m, es), s, a, ts)) -> OptMet<m, s, a, es>:
  match m:
    case None{}:
      OptMet{ST.st_null{}, ts, {==}, c}
    case Some{e}:
      match c:
        case MoreMet{t, us, _, (v, _), r}:
          OptMet{t, us, v, r}

def slice3(-b: A.CypherExpr, -i: Maybe<&2, A.CypherExpr>, -k: Maybe<&2, A.CypherExpr>, -by: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, hb: {SEM.sx(Some{b}, s, SEM.read_value{}, a) == R.eval_ok{u} : R.CypherEval<ST.SType>}, -ui: ST.SType, hi: {SEM.sx(i, s, SEM.read_value{}, a) == R.eval_ok{ui} : R.CypherEval<ST.SType>}, -uk: ST.SType, hk: {SEM.sx(k, s, SEM.read_value{}, a) == R.eval_ok{uk} : R.CypherEval<ST.SType>}, c: OptMet<by, s, a, Nil{}>) -> ValueMet(s, a, A.expr_slice{b, i, k, by}, ST.slice_type(u)):
  match c:
    case OptMet{uy, _, hy, _}:
      same(s, a, A.expr_slice{b, i, k, by}, ST.slice_type(u), bind_ok(SEM.sx(Some{b}, s, SEM.read_value{}, a), v => SEM.sfirst(SEM.sx(i, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx(k, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx(by, s, SEM.read_value{}, a), R.eval_ok{ST.slice_type(v)}))), u, ST.slice_type(u), hb,
        then_ok(SEM.sx(i, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx(k, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx(by, s, SEM.read_value{}, a), R.eval_ok{ST.slice_type(u)})), ui, ST.slice_type(u), hi,
          then_ok(SEM.sx(k, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx(by, s, SEM.read_value{}, a), R.eval_ok{ST.slice_type(u)}), uk, ST.slice_type(u), hk, first_ok(SEM.sx(by, s, SEM.read_value{}, a), R.eval_ok{ST.slice_type(u)}, uy, hy)))), {==})

def slice2(-b: A.CypherExpr, -i: Maybe<&2, A.CypherExpr>, -k: Maybe<&2, A.CypherExpr>, by: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, hb: {SEM.sx(Some{b}, s, SEM.read_value{}, a) == R.eval_ok{u} : R.CypherEval<ST.SType>}, -ui: ST.SType, hi: {SEM.sx(i, s, SEM.read_value{}, a) == R.eval_ok{ui} : R.CypherEval<ST.SType>}, c: OptMet<k, s, a, S.opt(by, Nil{})>) -> ValueMet(s, a, A.expr_slice{b, i, k, by}, ST.slice_type(u)):
  match c:
    case OptMet{uk, us, hk, r}:
      slice3(b, i, k, by, s, a, u, hb, ui, hi, uk, hk, opt_met(by, s, a, Nil{}, us, r))

def slice1(-b: A.CypherExpr, -i: Maybe<&2, A.CypherExpr>, k: Maybe<&2, A.CypherExpr>, +by: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, hb: {SEM.sx(Some{b}, s, SEM.read_value{}, a) == R.eval_ok{u} : R.CypherEval<ST.SType>}, c: OptMet<i, s, a, S.opt(k, S.opt(by, Nil{}))>) -> ValueMet(s, a, A.expr_slice{b, i, k, by}, ST.slice_type(u)):
  match c:
    case OptMet{ui, us, hi, r}:
      slice2(b, i, k, by, s, a, u, hb, ui, hi, opt_met(k, s, a, S.opt(by, Nil{}), us, r))

def m_not(-e: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, c: TestMet(s, a, e)) -> ValueMet(s, a, A.expr_unary{A.unary_not{}, e}, ST.st_bool{}):
  same(s, a, A.expr_unary{A.unary_not{}, e}, ST.st_bool{}, c, {==})

def m_sign(op: A.CypherUnaryOp, hs: {S.is_sign(op) == True{} : Bool}, -e: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, c: ValueMet(s, a, e, u)) -> ValueMet(s, a, A.expr_unary{op, e}, ST.numeric_type(u, ST.st_int{})):
  match op:
    case A.unary_not{}:
      no_bool(ValueMet(s, a, A.expr_unary{A.unary_not{}, e}, ST.numeric_type(u, ST.st_int{})), hs)
    case A.unary_plus{}:
      same(s, a, A.expr_unary{A.unary_plus{}, e}, ST.numeric_type(u, ST.st_int{}), bind_ok(SEM.sx(Some{e}, s, SEM.read_value{}, a), v => R.eval_ok{ST.numeric_type(v, ST.st_int{})}, u, ST.numeric_type(u, ST.st_int{}), read(s, a, e, u, c), {==}), {==})
    case A.unary_minus{}:
      same(s, a, A.expr_unary{A.unary_minus{}, e}, ST.numeric_type(u, ST.st_int{}), bind_ok(SEM.sx(Some{e}, s, SEM.read_value{}, a), v => R.eval_ok{ST.numeric_type(v, ST.st_int{})}, u, ST.numeric_type(u, ST.st_int{}), read(s, a, e, u, c), {==}), {==})

def binary_of(+logic: Bool, op: A.CypherBinaryOp, e: A.CypherExpr, f: A.CypherExpr, +s: S.Scope(), +a: ST.SAgg) -> Ans():
  SEM.sx_binary(logic, op, SEM.sx_operand(logic, SEM.sx(Some{e}, s, SEM.read_of(logic), a)), SEM.sx_operand(logic, SEM.sx(Some{f}, s, SEM.read_of(logic), a)))

def m_logic(+op: A.CypherBinaryOp, hl: {ST.is_logic(op) == True{} : Bool}, -e: A.CypherExpr, -f: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, c: TestMet(s, a, e), d: TestMet(s, a, f)) -> ValueMet(s, a, A.expr_binary{op, e, f}, ST.st_bool{}):
  same(s, a, A.expr_binary{op, e, f}, ST.st_bool{}, (%Equal.sym(Bool, ST.is_logic(op), True{}, hl) : {binary_of(_, op, e, f, s, a) == R.eval_ok{ST.st_bool{}} : R.CypherEval<ST.SType>};
    then_ok(SEM.sx_test(SEM.sx(Some{e}, s, SEM.read_test{}, a)), SEM.sx_test(SEM.sx(Some{f}, s, SEM.read_test{}, a)), ST.st_bool{}, ST.st_bool{}, c, d)), {==})

def is_typed(m: Maybe<&2, ST.SType>) -> Type:
  match m:
    case None{}:
      Empty
    case Some{_}:
      Unit

def no_type(-P: Type, -r: ST.SType, h: {None{} == Some{r} : Maybe<&2, ST.SType>}) -> P:
  Empty.absurd(P, (%Equal.sym(Maybe<&2, ST.SType>, None{}, Some{r}, h) : is_typed(_); Unit{}))

# an operator that reads two values is none that reads two truths
def not_logic(op: A.CypherBinaryOp, -t: ST.SType, -u: ST.SType, -r: ST.SType, h: {ST.operator_type(op, t, u) == Some{r} : Maybe<&2, ST.SType>}) -> {ST.is_logic(op) == False{} : Bool}:
  match op:
    case A.binary_or{}:
      no_type({True{} == False{} : Bool}, r, h)
    case A.binary_xor{}:
      no_type({True{} == False{} : Bool}, r, h)
    case A.binary_and{}:
      no_type({True{} == False{} : Bool}, r, h)
    case A.binary_eq{}:
      {==}
    case A.binary_neq{}:
      {==}
    case A.binary_lt{}:
      {==}
    case A.binary_le{}:
      {==}
    case A.binary_gt{}:
      {==}
    case A.binary_ge{}:
      {==}
    case A.binary_in{}:
      {==}
    case A.binary_starts_with{}:
      {==}
    case A.binary_ends_with{}:
      {==}
    case A.binary_contains{}:
      {==}
    case A.binary_add{}:
      {==}
    case A.binary_sub{}:
      {==}
    case A.binary_mul{}:
      {==}
    case A.binary_div{}:
      {==}
    case A.binary_mod{}:
      {==}
    case A.binary_pow{}:
      {==}
    case A.binary_is_null{}:
      {==}
    case A.binary_is_not_null{}:
      {==}

def m_operator(op: A.CypherBinaryOp, -e: A.CypherExpr, -f: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -u: ST.SType, -w: ST.SType, -t: ST.SType, c: ValueMet(s, a, e, u), d: ValueMet(s, a, f, w), +h: {ST.operator_type(op, u, w) == Some{t} : Maybe<&2, ST.SType>}) -> ValueMet(s, a, A.expr_binary{op, e, f}, t):
  same(s, a, A.expr_binary{op, e, f}, t, (%Equal.sym(Bool, ST.is_logic(op), False{}, not_logic(op, u, w, t, h)) : {binary_of(_, op, e, f, s, a) == R.eval_ok{t} : R.CypherEval<ST.SType>};
    bind_ok(SEM.sx(Some{e}, s, SEM.read_value{}, a), v => SEM.sbind(SEM.sx(Some{f}, s, SEM.read_value{}, a), z => SEM.typed(ST.operator_type(op, v, z), SEM.serr("InvalidArgumentType"))), u, t, read(s, a, e, u, c),
      bind_ok(SEM.sx(Some{f}, s, SEM.read_value{}, a), z => SEM.typed(ST.operator_type(op, u, z), SEM.serr("InvalidArgumentType")), w, t, read(s, a, f, w, d), typed_ok(ST.operator_type(op, u, w), SEM.serr("InvalidArgumentType"), t, h)))), {==})

# --- Calls ---

# the answer for a call's arguments
def args_answer(es: S.Exprs(), +name: String, +d: Bool, +s: S.Scope(), +test: Bool, +b: ST.SAgg) -> Ans():
  SEM.sx(Some{A.expr_function{name, es, d}}, s, SEM.read_args{test}, b)

def first_is(-t: ST.SType, -us: S.Types(), -ts: S.Types(), h: {t <> us == ts : List<&2, ST.SType>}) -> {R.eval_ok{t} == R.eval_ok{S.first(ts)} : R.CypherEval<ST.SType>}:
  %h : {R.eval_ok{t} == R.eval_ok{S.first(_)} : R.CypherEval<ST.SType>}
  {==}

def args_met(es: S.Exprs(), -name: String, -d: Bool, -s: S.Scope(), -b: ST.SAgg, -ts: S.Types(), c: TypesMet(es, s, b, ts)) -> {args_answer(es, name, d, s, False{}, b) == R.eval_ok{S.first(ts)} : R.CypherEval<ST.SType>}:
  match es:
    case Nil{}:
      %c : {R.eval_ok{ST.st_null{}} == R.eval_ok{S.first(_)} : R.CypherEval<ST.SType>}
      {==}
    case +e <> +rest:
      match c:
        case MoreMet{t, us, h, v, r}:
          bind_ok(SEM.sx(Some{e}, s, SEM.read_value{}, b), w => SEM.sfirst(SEM.sx(Some{A.expr_function{name, rest, d}}, s, SEM.read_args{False{}}, b), R.eval_ok{w}), t, S.first(ts), read(s, b, e, t, v),
            then_ok(SEM.sx(Some{A.expr_function{name, rest, d}}, s, SEM.read_args{False{}}, b), R.eval_ok{t}, S.first(us), S.first(ts), args_met(rest, name, d, s, b, us, r), first_is(t, us, ts, h)))

# a call that is none of an argument list: what is made of its arguments' answer
def call_answer(+c: SEM.SCall, es: S.Exprs(), +name: String, d: Bool, +s: S.Scope(), +a: ST.SAgg) -> Ans():
  SEM.sx_called(c, name, a, args_answer(es, name, d, s, SEM.call_reads_test(c), SEM.call_agg(c, a)))

def call_is(es: S.Exprs(), -name: String, -d: Bool, -s: S.Scope(), -a: ST.SAgg, -c: SEM.SCall, hc: {SEM.sx_call(SEM.read_value{}, name, d, es, a) == c : SEM.SCall}, -t: ST.SType, h: {call_answer(c, es, name, d, s, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> ValueMet(s, a, A.expr_function{name, es, d}, t):
  match es:
    case Nil{}:
      same(s, a, A.expr_function{name, Nil{}, d}, t, (%Equal.sym(SEM.SCall, SEM.sx_call(SEM.read_value{}, name, d, Nil{}, a), c, hc) : {call_answer(_, Nil{}, name, d, s, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}; h), {==})
    case e <> rest:
      same(s, a, A.expr_function{name, e <> rest, d}, t, (%Equal.sym(SEM.SCall, SEM.sx_call(SEM.read_value{}, name, d, e <> rest, a), c, hc) : {call_answer(_, e <> rest, name, d, s, a) == R.eval_ok{t} : R.CypherEval<ST.SType>}; h), {==})

def call_typed(-name: String, -r: Ans(), -ts: S.Types(), -t: ST.SType, h: {r == R.eval_ok{S.first(ts)} : R.CypherEval<ST.SType>}, g: {ST.call_type(String.to_lower(name), S.first(ts)) == Some{t} : Maybe<&2, ST.SType>}) -> {SEM.sx_call_type(name, r) == R.eval_ok{t} : R.CypherEval<ST.SType>}:
  bind_ok(r, u => SEM.typed(ST.call_type(String.to_lower(name), u), SEM.serr("InvalidArgumentType")), S.first(ts), t, h, typed_ok(ST.call_type(String.to_lower(name), S.first(ts)), SEM.serr("InvalidArgumentType"), t, g))

def name_is(-kind: ST.SFunction, -name: String, -es: S.Exprs(), -d: Bool, -a: ST.SAgg, h: {ST.function_kind(String.to_lower(name)) == kind : ST.SFunction}) -> {SEM.sx_call(SEM.read_value{}, name, d, es, a) == SEM.sx_name_call(kind, String.to_lower(name), d, es, a) : SEM.SCall}:
  %Equal.sym(ST.SFunction, ST.function_kind(String.to_lower(name)), kind, h) : {SEM.sx_name_call(_, String.to_lower(name), d, es, a) == SEM.sx_name_call(kind, String.to_lower(name), d, es, a) : SEM.SCall}
  {==}

def name_plain(-name: String, -es: S.Exprs(), -a: ST.SAgg, h: {ST.function_kind(String.to_lower(name)) == ST.function_plain{} : ST.SFunction}, hr: {ST.is_free_rand(String.to_lower(name), a) == False{} : Bool}) -> {SEM.sx_call(SEM.read_value{}, name, False{}, es, a) == SEM.call_plain{} : SEM.SCall}:
  Equal.trans(SEM.SCall, SEM.sx_call(SEM.read_value{}, name, False{}, es, a), SEM.sx_plain_call(False{}, ST.is_free_rand(String.to_lower(name), a)), SEM.call_plain{}, name_is(ST.function_plain{}, name, es, False{}, a, h),
    (%Equal.sym(Bool, ST.is_free_rand(String.to_lower(name), a), False{}, hr) : {SEM.sx_plain_call(False{}, _) == SEM.call_plain{} : SEM.SCall}; {==}))

def m_call(-name: String, +es: S.Exprs(), -s: S.Scope(), -a: ST.SAgg, -ts: S.Types(), -t: ST.SType, hf: {ST.function_kind(String.to_lower(name)) == ST.function_plain{} : ST.SFunction}, hr: {ST.is_free_rand(String.to_lower(name), a) == False{} : Bool}, c: TypesMet(es, s, a, ts), h: {ST.call_type(String.to_lower(name), S.first(ts)) == Some{t} : Maybe<&2, ST.SType>}) -> ValueMet(s, a, A.expr_function{name, es, False{}}, t):
  call_is(es, name, False{}, s, a, SEM.call_plain{}, name_plain(name, es, a, hf, hr), t,
    call_typed(name, args_answer(es, name, False{}, s, False{}, a), ts, t, args_met(es, name, False{}, s, a, ts, c), h))

def m_aggregate(-name: String, +es: S.Exprs(), -d: Bool, -s: S.Scope(), -ts: S.Types(), -t: ST.SType, ha: {ST.function_kind(String.to_lower(name)) == ST.function_aggregate{} : ST.SFunction}, c: TypesMet(es, s, ST.sagg_inside{}, ts), h: {ST.call_type(String.to_lower(name), S.first(ts)) == Some{t} : Maybe<&2, ST.SType>}) -> ValueMet(s, ST.sagg_allowed{}, A.expr_function{name, es, d}, t):
  call_is(es, name, d, s, ST.sagg_allowed{}, SEM.call_aggregate{}, name_is(ST.function_aggregate{}, name, es, d, ST.sagg_allowed{}, ha), t,
    call_typed(name, args_answer(es, name, d, s, False{}, ST.sagg_inside{}), ts, t, args_met(es, name, d, s, ST.sagg_inside{}, ts, c), h))

def m_shortest(-name: String, +p: A.CypherPattern, -s: S.Scope(), -a: ST.SAgg, h: {ST.function_kind(String.to_lower(name)) == ST.function_shortest{} : ST.SFunction}, c: TestMet(s, a, A.expr_pattern{p})) -> ValueMet(s, a, A.expr_function{name, [A.expr_pattern{p}], False{}}, ST.st_any{}):
  call_is([A.expr_pattern{p}], name, False{}, s, a, SEM.call_shortest{}, name_is(ST.function_shortest{}, name, [A.expr_pattern{p}], False{}, a, h), ST.st_any{},
    then_ok(args_answer([A.expr_pattern{p}], name, False{}, s, True{}, a), R.eval_ok{ST.st_any{}}, ST.st_bool{}, ST.st_any{},
      bind_ok(SEM.sx_test(SEM.sx(Some{A.expr_pattern{p}}, s, SEM.read_test{}, a)), u => R.eval_ok{u}, ST.st_bool{}, ST.st_bool{}, c, {==}), {==}))

# --- CASE, collections, comprehensions ---

def only_met(m: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, -ts: S.Types(), c: TypesMet(S.opt(m, Nil{}), s, a, ts)) -> {SEM.sx(m, s, SEM.read_value{}, a) == R.eval_ok{S.join_all(ts)} : R.CypherEval<ST.SType>}:
  match m:
    case None{}:
      %c : {R.eval_ok{ST.st_null{}} == R.eval_ok{S.join_all(_)} : R.CypherEval<ST.SType>}
      {==}
    case Some{+e}:
      match c:
        case MoreMet{t, us, h, (v, _), r}:
          %h : {SEM.sx(Some{e}, s, SEM.read_value{}, a) == R.eval_ok{S.join_all(_)} : R.CypherEval<ST.SType>}
          %r : {SEM.sx(Some{e}, s, SEM.read_value{}, a) == R.eval_ok{S.join_all(t <> _)} : R.CypherEval<ST.SType>}
          v

def m_case_else(+input: Maybe<&2, A.CypherExpr>, +other: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, -ti: S.Types(), -ts: S.Types(), c: TypesMet(S.opt(input, Nil{}), s, a, ti), d: TypesMet(S.opt(other, Nil{}), s, a, ts)) -> ValueMet(s, a, A.expr_case{input, Nil{}, other}, S.join_all(ts)):
  same(s, a, A.expr_case{input, Nil{}, other}, S.join_all(ts), then_ok(SEM.sx(input, s, SEM.read_value{}, a), SEM.sx(other, s, SEM.read_value{}, a), S.join_all(ti), S.join_all(ts), only_met(input, s, a, ti, c), only_met(other, s, a, ts, d)), {==})

# the WHEN's answer
def when_met(input: Maybe<&2, A.CypherExpr>, -w: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -f: Ans(), -t: ST.SType, c: ReadingsMet([S.when_reading(input, s, a, w)]), g: {f == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> {SEM.sfirst(SEM.sx_operand(Maybe.is_none(&2, A.CypherExpr, input), SEM.sx(Some{w}, s, SEM.read_of(Maybe.is_none(&2, A.CypherExpr, input)), a)), f) == R.eval_ok{t} : R.CypherEval<ST.SType>}:
  match input:
    case None{}:
      match c:
        case (h, _):
          then_ok(SEM.sx_test(SEM.sx(Some{w}, s, SEM.read_test{}, a)), f, ST.st_bool{}, t, h, g)
    case Some{_}:
      match c:
        case (SomeValue{u, (h, _)}, _):
          then_ok(SEM.sx(Some{w}, s, SEM.read_value{}, a), f, u, t, h, g)

def m_case_when(+input: Maybe<&2, A.CypherExpr>, +c: Maybe<&2, A.CypherExpr>, -w: A.CypherExpr, -e: A.CypherExpr, -rest: List<&2, A.CypherCaseBranch>, -other: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, -tc: S.Types(), -t: ST.SType, -r: ST.SType, d0: TypesMet(S.opt(c, Nil{}), s, a, tc), d1: ReadingsMet([S.when_reading(input, s, a, w)]), d2: ValueMet(s, a, e, t), d3: ValueMet(s, a, A.expr_case{input, rest, other}, r)) -> ValueMet(s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, ST.st_join(t, r)):
  -after = SEM.sbind(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{A.expr_case{input, rest, other}}, s, SEM.read_value{}, a), v => R.eval_ok{ST.st_join(u, v)}))
  same(s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, ST.st_join(t, r),
    then_ok(SEM.sx(c, s, SEM.read_value{}, a), SEM.sfirst(SEM.sx_operand(Maybe.is_none(&2, A.CypherExpr, input), SEM.sx(Some{w}, s, SEM.read_of(Maybe.is_none(&2, A.CypherExpr, input)), a)), after), S.join_all(tc), ST.st_join(t, r), only_met(c, s, a, tc, d0),
      when_met(input, w, s, a, after, ST.st_join(t, r), d1,
        bind_ok(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{A.expr_case{input, rest, other}}, s, SEM.read_value{}, a), v => R.eval_ok{ST.st_join(u, v)}), t, ST.st_join(t, r), read(s, a, e, t, d2),
          bind_ok(SEM.sx(Some{A.expr_case{input, rest, other}}, s, SEM.read_value{}, a), v => R.eval_ok{ST.st_join(t, v)}, r, ST.st_join(t, r), read(s, a, A.expr_case{input, rest, other}, r, d3), {==})))), {==})

def list_met(es: S.Exprs(), -s: S.Scope(), -a: ST.SAgg, -ts: S.Types(), c: TypesMet(es, s, a, ts)) -> {SEM.sx(Some{A.expr_list{es}}, s, SEM.read_value{}, a) == R.eval_ok{ST.st_list{S.join_all(ts)}} : R.CypherEval<ST.SType>}:
  match es:
    case Nil{}:
      %c : {R.eval_ok{ST.st_list{ST.st_null{}}} == R.eval_ok{ST.st_list{S.join_all(_)}} : R.CypherEval<ST.SType>}
      {==}
    case +e <> +rest:
      match c:
        case MoreMet{t, us, h, v, r}:
          %h : {SEM.sx(Some{A.expr_list{e <> rest}}, s, SEM.read_value{}, a) == R.eval_ok{ST.st_list{S.join_all(_)}} : R.CypherEval<ST.SType>}
          bind_ok(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{A.expr_list{rest}}, s, SEM.read_value{}, a), w => R.eval_ok{ST.st_list{ST.st_join(u, ST.st_elem(w))}}), t, ST.st_list{S.join_all(t <> us)}, read(s, a, e, t, v),
            bind_ok(SEM.sx(Some{A.expr_list{rest}}, s, SEM.read_value{}, a), w => R.eval_ok{ST.st_list{ST.st_join(t, ST.st_elem(w))}}, ST.st_list{S.join_all(us)}, ST.st_list{S.join_all(t <> us)}, list_met(rest, s, a, us, r), {==}))

def m_list(es: S.Exprs(), -s: S.Scope(), -a: ST.SAgg, -ts: S.Types(), c: TypesMet(es, s, a, ts)) -> ValueMet(s, a, A.expr_list{es}, ST.st_list{S.join_all(ts)}):
  match es:
    case Nil{}:
      same(s, a, A.expr_list{Nil{}}, ST.st_list{S.join_all(ts)}, list_met(Nil{}, s, a, ts, c), {==})
    case +e <> +rest:
      same(s, a, A.expr_list{e <> rest}, ST.st_list{S.join_all(ts)}, list_met(e <> rest, s, a, ts, c), {==})

def map_met(items: List<&2, A.CypherMapEntryExpr>, -s: S.Scope(), -a: ST.SAgg, -ts: S.Types(), c: TypesMet(S.entry_values(items), s, a, ts)) -> {SEM.sx(Some{A.expr_map{items}}, s, SEM.read_value{}, a) == R.eval_ok{ST.st_map{}} : R.CypherEval<ST.SType>}:
  match items:
    case Nil{}:
      {==}
    case A.cypher_map_entry_expr{k, +e} <> +rest:
      match c:
        case MoreMet{t, us, h, v, r}:
          then_ok(SEM.sx(Some{e}, s, SEM.read_value{}, a), SEM.sx(Some{A.expr_map{rest}}, s, SEM.read_value{}, a), t, ST.st_map{}, read(s, a, e, t, v), map_met(rest, s, a, us, r))

def m_map(items: List<&2, A.CypherMapEntryExpr>, -s: S.Scope(), -a: ST.SAgg, -ts: S.Types(), c: TypesMet(S.entry_values(items), s, a, ts)) -> ValueMet(s, a, A.expr_map{items}, ST.st_map{}):
  match items:
    case Nil{}:
      same(s, a, A.expr_map{Nil{}}, ST.st_map{}, {==}, {==})
    case A.cypher_map_entry_expr{+k, +e} <> +rest:
      same(s, a, A.expr_map{A.cypher_map_entry_expr{k, e} <> rest}, ST.st_map{}, map_met(A.cypher_map_entry_expr{k, e} <> rest, s, a, ts, c), {==})

def where_met(m: Maybe<&2, A.CypherExpr>, -s: S.Scope(), -a: ST.SAgg, c: ReadingsMet(S.test_if(s, a, m))) -> {SEM.sx_test(SEM.sx(m, s, SEM.read_test{}, a)) == R.eval_ok{ST.st_bool{}} : R.CypherEval<ST.SType>}:
  match m:
    case None{}:
      {==}
    case Some{e}:
      match c:
        case (h, _):
          h

def m_comprehension(-x: String, -e: A.CypherExpr, +w: Maybe<&2, A.CypherExpr>, -f: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, -v: ST.SType, c: ValueMet(s, a, e, t), d: ReadingsMet(S.test_if(ST.bind(x, ST.st_elem(t), s), ST.local(a), w)), b: ValueMet(ST.bind(x, ST.st_elem(t), s), ST.local(a), f, v)) -> ValueMet(s, a, A.expr_list_comprehension{x, e, w, f}, ST.st_list{v}):
  same(s, a, A.expr_list_comprehension{x, e, w, f}, ST.st_list{v},
    bind_ok(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sfirst(SEM.sx_test(SEM.sx(w, ST.bind(x, ST.st_elem(u), s), SEM.read_test{}, ST.local(a))), SEM.sbind(SEM.sx(Some{f}, ST.bind(x, ST.st_elem(u), s), SEM.read_value{}, ST.local(a)), z => R.eval_ok{ST.st_list{z}})), t, ST.st_list{v}, read(s, a, e, t, c),
      then_ok(SEM.sx_test(SEM.sx(w, ST.bind(x, ST.st_elem(t), s), SEM.read_test{}, ST.local(a))), SEM.sbind(SEM.sx(Some{f}, ST.bind(x, ST.st_elem(t), s), SEM.read_value{}, ST.local(a)), z => R.eval_ok{ST.st_list{z}}), ST.st_bool{}, ST.st_list{v}, where_met(w, ST.bind(x, ST.st_elem(t), s), ST.local(a), d),
        bind_ok(SEM.sx(Some{f}, ST.bind(x, ST.st_elem(t), s), SEM.read_value{}, ST.local(a)), z => R.eval_ok{ST.st_list{z}}, v, ST.st_list{v}, read(ST.bind(x, ST.st_elem(t), s), ST.local(a), f, v, b), {==}))), {==})

def m_quantifier(-q: A.CypherQuantifierKind, -x: String, -e: A.CypherExpr, -w: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, c: ValueMet(s, a, e, t), d: TestMet(ST.bind(x, ST.st_elem(t), s), ST.local(a), w)) -> ValueMet(s, a, A.expr_quantifier{q, x, e, w}, ST.st_bool{}):
  same(s, a, A.expr_quantifier{q, x, e, w}, ST.st_bool{}, bind_ok(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sx_test(SEM.sx(Some{w}, ST.bind(x, ST.st_elem(u), s), SEM.read_test{}, ST.local(a))), t, ST.st_bool{}, read(s, a, e, t, c), d), {==})

def m_reduce(-y: String, -i: A.CypherExpr, -x: String, -e: A.CypherExpr, -f: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -ti: ST.SType, -t: ST.SType, -v: ST.SType, c: ValueMet(s, a, i, ti), d: ValueMet(s, a, e, t), b: ValueMet(ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(t), s)), ST.local(a), f, v)) -> ValueMet(s, a, A.expr_reduce{y, i, x, e, f}, ST.st_join(ti, v)):
  same(s, a, A.expr_reduce{y, i, x, e, f}, ST.st_join(ti, v),
    bind_ok(SEM.sx(Some{i}, s, SEM.read_value{}, a), p => SEM.sbind(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{f}, ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(u), s)), SEM.read_value{}, ST.local(a)), z => R.eval_ok{ST.st_join(p, z)})), ti, ST.st_join(ti, v), read(s, a, i, ti, c),
      bind_ok(SEM.sx(Some{e}, s, SEM.read_value{}, a), u => SEM.sbind(SEM.sx(Some{f}, ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(u), s)), SEM.read_value{}, ST.local(a)), z => R.eval_ok{ST.st_join(ti, z)}), t, ST.st_join(ti, v), read(s, a, e, t, d),
        bind_ok(SEM.sx(Some{f}, ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(t), s)), SEM.read_value{}, ST.local(a)), z => R.eval_ok{ST.st_join(ti, z)}, v, ST.st_join(ti, v), read(ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(t), s)), ST.local(a), f, v, b), {==}))), {==})

# --- Patterns ---

# the expressions that hold a pattern
type Form is Data:
  form_tested{}
  form_exists{}
  form_matched{v: String, c: Maybe<&2, A.CypherExpr>, f: A.CypherExpr}

def form(fm: Form, ps: List<&2, A.CypherPatternPart>) -> A.CypherExpr:
  match fm:
    case form_tested{}:
      A.expr_pattern{A.cypher_pattern{ps}}
    case form_exists{}:
      A.expr_exists{A.cypher_pattern{ps}}
    case form_matched{v, c, f}:
      A.expr_pattern_comprehension{v, A.cypher_pattern{ps}, c, f}

# the answer for the parts left
def within(fm: Form, ps: List<&2, A.CypherPatternPart>, +all: S.Scope(), +out: S.Scope(), +a: ST.SAgg) -> Ans():
  SEM.sx(Some{form(fm, ps)}, all, SEM.read_within{out}, a)

def test_met(test: Maybe<&2, A.CypherExpr>, -own: S.Scope(), -rest: Ans(), -rs: List<&2, S.Reading>, -t: Ans(), m: ReadingsMet(S.test_in(own, test, rs)), k: ReadingsMet(rs) -> {rest == t : R.CypherEval<ST.SType>}) -> {SEM.sfirst(SEM.sx_test(SEM.sx(test, own, SEM.read_test{}, ST.sagg_forbidden{})), rest) == t : R.CypherEval<ST.SType>}:
  match test:
    case None{}:
      k(m)
    case Some{e}:
      match m:
        case (h, r):
          Equal.trans(R.CypherEval<ST.SType>, SEM.sfirst(SEM.sx_test(SEM.sx(Some{e}, own, SEM.read_test{}, ST.sagg_forbidden{})), rest), rest, t, first_ok(SEM.sx_test(SEM.sx(Some{e}, own, SEM.read_test{}, ST.sagg_forbidden{})), rest, ST.st_bool{}, h), k(r))

def element_met(props: Maybe<&2, A.CypherExpr>, test: Maybe<&2, A.CypherExpr>, -all: S.Scope(), -own: S.Scope(), -rest: Ans(), -rs: List<&2, S.Reading>, -t: Ans(), m: ReadingsMet(prefix(props, test, all, own, rs)), k: ReadingsMet(rs) -> {rest == t : R.CypherEval<ST.SType>}) -> {SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, own, SEM.read_test{}, ST.sagg_forbidden{}), rest) == t : R.CypherEval<ST.SType>}:
  match props:
    case None{}:
      test_met(test, own, rest, rs, t, m, k)
    case Some{e}:
      match m:
        case (SomeValue{u, (h, _)}, r):
          Equal.trans(R.CypherEval<ST.SType>, SEM.sfirst(SEM.sx(Some{e}, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sfirst(SEM.sx_test(SEM.sx(test, own, SEM.read_test{}, ST.sagg_forbidden{})), rest)), SEM.sfirst(SEM.sx_test(SEM.sx(test, own, SEM.read_test{}, ST.sagg_forbidden{})), rest), t, first_ok(SEM.sx(Some{e}, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sfirst(SEM.sx_test(SEM.sx(test, own, SEM.read_test{}, ST.sagg_forbidden{})), rest), u, h), test_met(test, own, rest, rs, t, r, k))

# where every reading of the parts is met, they add no error
def walk_met(ps: List<&2, A.CypherPatternPart>, +fm: Form, -all: S.Scope(), -out: S.Scope(), -a: ST.SAgg, m: ReadingsMet(S.parts_readings(ps, all, out))) -> {within(fm, ps, all, out, a) == within(fm, Nil{}, all, out, a) : R.CypherEval<ST.SType>}:
  match ps:
    case Nil{}:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps1:
      match fm:
        case form_tested{}:
          element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_tested{}, ps1, all, out, a), S.parts_readings(ps1, all, out), within(form_tested{}, Nil{}, all, out, a), m, m2 => walk_met(ps1, form_tested{}, all, out, a, m2))
        case form_exists{}:
          element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_exists{}, ps1, all, out, a), S.parts_readings(ps1, all, out), within(form_exists{}, Nil{}, all, out, a), m, m2 => walk_met(ps1, form_exists{}, all, out, a, m2))
        case form_matched{+v, +c, +f}:
          element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_matched{v, c, f}, ps1, all, out, a), S.parts_readings(ps1, all, out), within(form_matched{v, c, f}, Nil{}, all, out, a), m, m2 => walk_met(ps1, form_matched{v, c, f}, all, out, a, m2))
    case A.pattern_part_anonymous{A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps1:
      match fm:
        case form_tested{}:
          element_met(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), within(form_tested{}, A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a)), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out)), within(form_tested{}, Nil{}, all, out, a), m, m1 => element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_tested{}, A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a), S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out), within(form_tested{}, Nil{}, all, out, a), m1, m2 => walk_met(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, form_tested{}, all, out, a, m2)))
        case form_exists{}:
          element_met(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), within(form_exists{}, A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a)), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out)), within(form_exists{}, Nil{}, all, out, a), m, m1 => element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_exists{}, A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a), S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out), within(form_exists{}, Nil{}, all, out, a), m1, m2 => walk_met(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, form_exists{}, all, out, a, m2)))
        case form_matched{+v, +c, +f}:
          element_met(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), within(form_matched{v, c, f}, A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a)), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out)), within(form_matched{v, c, f}, Nil{}, all, out, a), m, m1 => element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_matched{v, c, f}, A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a), S.parts_readings(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, all, out), within(form_matched{v, c, f}, Nil{}, all, out, a), m1, m2 => walk_met(A.pattern_part_anonymous{A.cypher_pattern_chain{start, segments}} <> ps1, form_matched{v, c, f}, all, out, a, m2)))
    case A.pattern_part_named{+kv, A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps1:
      match fm:
        case form_tested{}:
          element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_tested{}, ps1, all, out, a), S.parts_readings(ps1, all, out), within(form_tested{}, Nil{}, all, out, a), m, m2 => walk_met(ps1, form_tested{}, all, out, a, m2))
        case form_exists{}:
          element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_exists{}, ps1, all, out, a), S.parts_readings(ps1, all, out), within(form_exists{}, Nil{}, all, out, a), m, m2 => walk_met(ps1, form_exists{}, all, out, a, m2))
        case form_matched{+v, +c, +f}:
          element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_matched{v, c, f}, ps1, all, out, a), S.parts_readings(ps1, all, out), within(form_matched{v, c, f}, Nil{}, all, out, a), m, m2 => walk_met(ps1, form_matched{v, c, f}, all, out, a, m2))
    case A.pattern_part_named{+kv, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps1:
      match fm:
        case form_tested{}:
          element_met(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), within(form_tested{}, A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a)), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out)), within(form_tested{}, Nil{}, all, out, a), m, m1 => element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_tested{}, A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a), S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out), within(form_tested{}, Nil{}, all, out, a), m1, m2 => walk_met(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, form_tested{}, all, out, a, m2)))
        case form_exists{}:
          element_met(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), within(form_exists{}, A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a)), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out)), within(form_exists{}, Nil{}, all, out, a), m, m1 => element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_exists{}, A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a), S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out), within(form_exists{}, Nil{}, all, out, a), m1, m2 => walk_met(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, form_exists{}, all, out, a, m2)))
        case form_matched{+v, +c, +f}:
          element_met(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), within(form_matched{v, c, f}, A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a)), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out)), within(form_matched{v, c, f}, Nil{}, all, out, a), m, m1 => element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_matched{v, c, f}, A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a), S.parts_readings(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, all, out), within(form_matched{v, c, f}, Nil{}, all, out, a), m1, m2 => walk_met(A.pattern_part_named{kv, A.cypher_pattern_chain{start, segments}} <> ps1, form_matched{v, c, f}, all, out, a, m2)))
    case A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{A.cypher_node_pattern{+x, +labels, +props, +test}, Nil{}}} <> +ps1:
      match fm:
        case form_tested{}:
          element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_tested{}, ps1, all, out, a), S.parts_readings(ps1, all, out), within(form_tested{}, Nil{}, all, out, a), m, m2 => walk_met(ps1, form_tested{}, all, out, a, m2))
        case form_exists{}:
          element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_exists{}, ps1, all, out, a), S.parts_readings(ps1, all, out), within(form_exists{}, Nil{}, all, out, a), m, m2 => walk_met(ps1, form_exists{}, all, out, a, m2))
        case form_matched{+v, +c, +f}:
          element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_matched{v, c, f}, ps1, all, out, a), S.parts_readings(ps1, all, out), within(form_matched{v, c, f}, Nil{}, all, out, a), m, m2 => walk_met(ps1, form_matched{v, c, f}, all, out, a, m2))
    case A.pattern_part_shortest{+kv, +ka, A.cypher_pattern_chain{+start, A.cypher_relationship_segment{A.cypher_relationship_pattern{+dir, +r, +kinds, +range, +rprops, +rtest}, A.cypher_node_pattern{+x, +labels, +props, +test}} <> +segments}} <> +ps1:
      match fm:
        case form_tested{}:
          element_met(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), within(form_tested{}, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a)), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out)), within(form_tested{}, Nil{}, all, out, a), m, m1 => element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_tested{}, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a), S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out), within(form_tested{}, Nil{}, all, out, a), m1, m2 => walk_met(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, form_tested{}, all, out, a, m2)))
        case form_exists{}:
          element_met(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), within(form_exists{}, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a)), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out)), within(form_exists{}, Nil{}, all, out, a), m, m1 => element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_exists{}, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a), S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out), within(form_exists{}, Nil{}, all, out, a), m1, m2 => walk_met(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, form_exists{}, all, out, a, m2)))
        case form_matched{+v, +c, +f}:
          element_met(rprops, rtest, all, ST.bind_maybe(r, ST.st_rel{}, all), SEM.sx_element(SEM.sx(props, all, SEM.read_value{}, ST.sagg_forbidden{}), SEM.sx(test, ST.bind_maybe(x, ST.st_node{}, out), SEM.read_test{}, ST.sagg_forbidden{}), within(form_matched{v, c, f}, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a)), S.node_readings(A.cypher_node_pattern{x, labels, props, test}, all, out, S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out)), within(form_matched{v, c, f}, Nil{}, all, out, a), m, m1 => element_met(props, test, all, ST.bind_maybe(x, ST.st_node{}, out), within(form_matched{v, c, f}, A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out, a), S.parts_readings(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, all, out), within(form_matched{v, c, f}, Nil{}, all, out, a), m1, m2 => walk_met(A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, segments}} <> ps1, form_matched{v, c, f}, all, out, a, m2)))

# a whole expression is checked as its parts, with the pattern's names bound
def enter_tested(ps: List<&2, A.CypherPatternPart>, -s: S.Scope(), -a: ST.SAgg) -> {SEM.sx(Some{form(form_tested{}, ps)}, s, SEM.read_test{}, a) == SEM.sx_bound(ST.bound_in(ST.bind_parts(ps, Nil{}), s), within(form_tested{}, ps, ST.bind_parts(ps, s), s, a)) : R.CypherEval<ST.SType>}:
  match ps:
    case Nil{}:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}
    case A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}
    case A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}

def enter_exists_value(ps: List<&2, A.CypherPatternPart>, -s: S.Scope(), -a: ST.SAgg) -> {SEM.sx(Some{form(form_exists{}, ps)}, s, SEM.read_value{}, a) == within(form_exists{}, ps, ST.bind_parts(ps, s), s, a) : R.CypherEval<ST.SType>}:
  match ps:
    case Nil{}:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}
    case A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}
    case A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}

def enter_exists_test(ps: List<&2, A.CypherPatternPart>, -s: S.Scope(), -a: ST.SAgg) -> {SEM.sx(Some{form(form_exists{}, ps)}, s, SEM.read_test{}, a) == within(form_exists{}, ps, ST.bind_parts(ps, s), s, a) : R.CypherEval<ST.SType>}:
  match ps:
    case Nil{}:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}
    case A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}
    case A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}

def enter_matched_value(ps: List<&2, A.CypherPatternPart>, -v: String, -c: Maybe<&2, A.CypherExpr>, -f: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg) -> {SEM.sx(Some{form(form_matched{v, c, f}, ps)}, s, SEM.read_value{}, a) == within(form_matched{v, c, f}, ps, ST.bind_parts(ps, s), s, a) : R.CypherEval<ST.SType>}:
  match ps:
    case Nil{}:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}
    case A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}
    case A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}

def enter_matched_test(ps: List<&2, A.CypherPatternPart>, -v: String, -c: Maybe<&2, A.CypherExpr>, -f: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg) -> {SEM.sx(Some{form(form_matched{v, c, f}, ps)}, s, SEM.read_test{}, a) == within(form_matched{v, c, f}, ps, ST.bind_parts(ps, s), s, a) : R.CypherEval<ST.SType>}:
  match ps:
    case Nil{}:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_anonymous{A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}
    case A.pattern_part_named{kv, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_named{kv, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}
    case A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{A.cypher_node_pattern{x, labels, props, test}, Nil{}}} <> ps1:
      {==}
    case A.pattern_part_shortest{kv, ka, A.cypher_pattern_chain{start, A.cypher_relationship_segment{A.cypher_relationship_pattern{dir, r, kinds, range, rprops, rtest}, A.cypher_node_pattern{x, labels, props, test}} <> segments}} <> ps1:
      {==}

def m_test_pattern(p: A.CypherPattern, -s: S.Scope(), -a: ST.SAgg, hb: {ST.bound_in(ST.bind_pattern(p, Nil{}), s) == True{} : Bool}, m: ReadingsMet(S.readings(p, s))) -> TestMet(s, a, A.expr_pattern{p}):
  match p:
    case A.cypher_pattern{+ps}:
      test_ok(SEM.sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, s, SEM.read_test{}, a), ST.st_bool{},
        Equal.trans(R.CypherEval<ST.SType>, SEM.sx(Some{A.expr_pattern{A.cypher_pattern{ps}}}, s, SEM.read_test{}, a), SEM.sx_bound(ST.bound_in(ST.bind_parts(ps, Nil{}), s), within(form_tested{}, ps, ST.bind_parts(ps, s), s, a)), R.eval_ok{ST.st_bool{}},
          enter_tested(ps, s, a),
          (%Equal.sym(Bool, ST.bound_in(ST.bind_parts(ps, Nil{}), s), True{}, hb) : {SEM.sx_bound(_, within(form_tested{}, ps, ST.bind_parts(ps, s), s, a)) == R.eval_ok{ST.st_bool{}} : R.CypherEval<ST.SType>};
            walk_met(ps, form_tested{}, ST.bind_parts(ps, s), s, a, m))), {==})

def entered(-e: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, -w: Ans(), hv: {SEM.sx(Some{e}, s, SEM.read_value{}, a) == w : R.CypherEval<ST.SType>}, ht: {SEM.sx(Some{e}, s, SEM.read_test{}, a) == w : R.CypherEval<ST.SType>}, +h: {w == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> ValueMet(s, a, e, t):
  (Equal.trans(R.CypherEval<ST.SType>, SEM.sx(Some{e}, s, SEM.read_value{}, a), w, R.eval_ok{t}, hv, h), Equal.trans(R.CypherEval<ST.SType>, SEM.sx(Some{e}, s, SEM.read_test{}, a), w, R.eval_ok{t}, ht, h))

def m_exists(p: A.CypherPattern, -s: S.Scope(), -a: ST.SAgg, m: ReadingsMet(S.readings(p, s))) -> ValueMet(s, a, A.expr_exists{p}, ST.st_bool{}):
  match p:
    case A.cypher_pattern{+ps}:
      entered(A.expr_exists{A.cypher_pattern{ps}}, s, a, ST.st_bool{}, within(form_exists{}, ps, ST.bind_parts(ps, s), s, a), enter_exists_value(ps, s, a), enter_exists_test(ps, s, a), walk_met(ps, form_exists{}, ST.bind_parts(ps, s), s, a, m))

def m_matched(+v: String, p: A.CypherPattern, +c: Maybe<&2, A.CypherExpr>, +f: A.CypherExpr, -s: S.Scope(), -a: ST.SAgg, -t: ST.SType, m: ReadingsMet(S.readings(p, s)), d: ReadingsMet(S.test_if(ST.bind_pattern(p, s), ST.sagg_forbidden{}, c)), b: ValueMet(ST.bind_pattern(p, s), ST.local(a), f, t)) -> ValueMet(s, a, A.expr_pattern_comprehension{v, p, c, f}, ST.st_list{t}):
  match p:
    case A.cypher_pattern{+ps}:
      entered(A.expr_pattern_comprehension{v, A.cypher_pattern{ps}, c, f}, s, a, ST.st_list{t}, within(form_matched{v, c, f}, ps, ST.bind_parts(ps, s), s, a), enter_matched_value(ps, v, c, f, s, a), enter_matched_test(ps, v, c, f, s, a),
        Equal.trans(R.CypherEval<ST.SType>, within(form_matched{v, c, f}, ps, ST.bind_parts(ps, s), s, a), within(form_matched{v, c, f}, Nil{}, ST.bind_parts(ps, s), s, a), R.eval_ok{ST.st_list{t}},
          walk_met(ps, form_matched{v, c, f}, ST.bind_parts(ps, s), s, a, m),
          then_ok(SEM.sx_test(SEM.sx(c, ST.bind_parts(ps, s), SEM.read_test{}, ST.sagg_forbidden{})), SEM.sbind(SEM.sx(Some{f}, ST.bind_parts(ps, s), SEM.read_value{}, ST.local(a)), z => R.eval_ok{ST.st_list{z}}), ST.st_bool{}, ST.st_list{t}, where_met(c, ST.bind_parts(ps, s), ST.sagg_forbidden{}, d),
            bind_ok(SEM.sx(Some{f}, ST.bind_parts(ps, s), SEM.read_value{}, ST.local(a)), z => R.eval_ok{ST.st_list{z}}, t, ST.st_list{t}, read(ST.bind_parts(ps, s), ST.local(a), f, t, b), {==}))))

# --- Completeness --------------------------------------------------------------------------------

def complete(-j: S.Judgment, d: S.Valid<j>) -> Met(j):
  match d:
    case S.Literal{s, a, v, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_literal{v}, ST.type_of(v)}, of) : Met(_)
      ({==}, {==})
    case S.Variable{s, a, x, t, +h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_variable{x}, t}, of) : Met(_)
      same(s, a, A.expr_variable{x}, t, typed_ok(ST.scope_get(x, s), SEM.serr("UndefinedVariable"), t, h), {==})
    case S.Parameter{s, a, x, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_parameter{x}, ST.st_any{}}, of) : Met(_)
      ({==}, {==})
    case S.Property{s, a, e, k, t, r, e1, +h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_property{e, k}, r}, of) : Met(_)
      m_property(e, k, s, a, t, r, complete(S.has_type{s, a, e, t}, e1), h)
    case S.LabelTest{s, a, e, l, t, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_label_test{e, l}, ST.st_bool{}}, of) : Met(_)
      m_label(e, l, s, a, t, complete(S.has_type{s, a, e, t}, e1))
    case S.Index{s, a, e, i, t, ti, r, e1, e2, +h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_index{e, i}, r}, of) : Met(_)
      m_index(e, i, s, a, t, ti, r, complete(S.has_type{s, a, e, t}, e1), complete(S.has_type{s, a, i, ti}, e2), h)
    case S.Slice{s, a, e, +i, +k, +by, t, ts, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_slice{e, i, k, by}, ST.slice_type(t)}, of) : Met(_)
      slice1(e, i, k, by, s, a, t, read(s, a, e, t, complete(S.has_type{s, a, e, t}, e1)), opt_met(i, s, a, S.opt(k, S.opt(by, Nil{})), ts, complete(S.have_types{s, a, S.opt(i, S.opt(k, S.opt(by, Nil{}))), ts}, e2)))
    case S.Not{s, a, e, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_unary{A.unary_not{}, e}, ST.st_bool{}}, of) : Met(_)
      m_not(e, s, a, complete(S.is_test{s, a, e}, e1))
    case S.Sign{s, a, +op, e, t, e1, +h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_unary{op, e}, ST.numeric_type(t, ST.st_int{})}, of) : Met(_)
      m_sign(op, h, e, s, a, t, complete(S.has_type{s, a, e, t}, e1))
    case S.Logic{s, a, +op, e, f, +h, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_binary{op, e, f}, ST.st_bool{}}, of) : Met(_)
      m_logic(op, h, e, f, s, a, complete(S.is_test{s, a, e}, e1), complete(S.is_test{s, a, f}, e2))
    case S.Operator{s, a, +op, e, f, t, u, r, e1, e2, +h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_binary{op, e, f}, r}, of) : Met(_)
      m_operator(op, e, f, s, a, t, u, r, complete(S.has_type{s, a, e, t}, e1), complete(S.has_type{s, a, f, u}, e2), h)
    case S.Call{s, a, f, +es, ts, r, +hf, +hr, e1, +h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_function{f, es, False{}}, r}, of) : Met(_)
      m_call(f, es, s, a, ts, r, hf, hr, complete(S.have_types{s, a, es, ts}, e1), h)
    case S.Aggregate{s, f, +es, d, ts, r, +hf, e1, +h, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, ST.sagg_allowed{}, A.expr_function{f, es, d}, r}, of) : Met(_)
      m_aggregate(f, es, d, s, ts, r, hf, complete(S.have_types{s, ST.sagg_inside{}, es, ts}, e1), h)
    case S.CountStar{s, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, ST.sagg_allowed{}, A.expr_count_star{}, ST.st_int{}}, of) : Met(_)
      ({==}, {==})
    case S.Shortest{s, a, f, +p, +hf, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_function{f, [A.expr_pattern{p}], False{}}, ST.st_any{}}, of) : Met(_)
      m_shortest(f, p, s, a, hf, complete(S.is_test{s, a, A.expr_pattern{p}}, e1))
    case S.CaseWhen{s, a, +input, +c, w, e, rest, +other, tc, t, r, e0, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_case{input, A.cypher_case_branch{c, w, e} <> rest, other}, ST.st_join(t, r)}, of) : Met(_)
      m_case_when(input, c, w, e, rest, other, s, a, tc, t, r, complete(S.have_types{s, a, S.opt(c, Nil{}), tc}, e0), complete(S.are_valid{[S.when_reading(input, s, a, w)]}, e1), complete(S.has_type{s, a, e, t}, e2), complete(S.has_type{s, a, A.expr_case{input, rest, other}, r}, e3))
    case S.CaseElse{s, a, +input, +other, ti, ts, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_case{input, Nil{}, other}, S.join_all(ts)}, of) : Met(_)
      m_case_else(input, other, s, a, ti, ts, complete(S.have_types{s, a, S.opt(input, Nil{}), ti}, e1), complete(S.have_types{s, a, S.opt(other, Nil{}), ts}, e2))
    case S.ListOf{s, a, +es, ts, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_list{es}, ST.st_list{S.join_all(ts)}}, of) : Met(_)
      m_list(es, s, a, ts, complete(S.have_types{s, a, es, ts}, e1))
    case S.MapOf{s, a, +items, ts, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_map{items}, ST.st_map{}}, of) : Met(_)
      m_map(items, s, a, ts, complete(S.have_types{s, a, S.entry_values(items), ts}, e1))
    case S.Comprehension{s, a, x, e, +w, f, t, u, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_list_comprehension{x, e, w, f}, ST.st_list{u}}, of) : Met(_)
      m_comprehension(x, e, w, f, s, a, t, u, complete(S.has_type{s, a, e, t}, e1), complete(S.are_valid{S.test_if(ST.bind(x, ST.st_elem(t), s), ST.local(a), w)}, e2), complete(S.has_type{ST.bind(x, ST.st_elem(t), s), ST.local(a), f, u}, e3))
    case S.Quantifier{s, a, q, x, e, w, t, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_quantifier{q, x, e, w}, ST.st_bool{}}, of) : Met(_)
      m_quantifier(q, x, e, w, s, a, t, complete(S.has_type{s, a, e, t}, e1), complete(S.is_test{ST.bind(x, ST.st_elem(t), s), ST.local(a), w}, e2))
    case S.Reduce{s, a, y, i, x, e, f, ti, t, u, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_reduce{y, i, x, e, f}, ST.st_join(ti, u)}, of) : Met(_)
      m_reduce(y, i, x, e, f, s, a, ti, t, u, complete(S.has_type{s, a, i, ti}, e1), complete(S.has_type{s, a, e, t}, e2), complete(S.has_type{ST.bind(y, ST.st_any{}, ST.bind(x, ST.st_elem(t), s)), ST.local(a), f, u}, e3))
    case S.Exists{s, a, +p, e1, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_exists{p}, ST.st_bool{}}, of) : Met(_)
      m_exists(p, s, a, complete(S.are_valid{S.readings(p, s)}, e1))
    case S.PatternComprehension{s, a, +x, +p, +w, +e, t, e1, e2, e3, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_pattern_comprehension{x, p, w, e}, ST.st_list{t}}, of) : Met(_)
      m_matched(x, p, w, e, s, a, t, complete(S.are_valid{S.readings(p, s)}, e1), complete(S.are_valid{S.test_if(ST.bind_pattern(p, s), ST.sagg_forbidden{}, w)}, e2), complete(S.has_type{ST.bind_pattern(p, s), ST.local(a), e, t}, e3))
    case S.ExistsQuery{s, a, q, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_exists_subquery{q}, ST.st_bool{}}, of) : Met(_)
      ({==}, {==})
    case S.CountQuery{s, a, q, of}:
      %Equal.sym(S.Judgment, j, S.has_type{s, a, A.expr_count_subquery{q}, ST.st_int{}}, of) : Met(_)
      ({==}, {==})
    case S.TestValue{s, a, e, t, e1, +h, of}:
      %Equal.sym(S.Judgment, j, S.is_test{s, a, e}, of) : Met(_)
      test_ok(SEM.sx(Some{e}, s, SEM.read_test{}, a), t, read_tested(s, a, e, t, complete(S.has_type{s, a, e, t}, e1)), h)
    case S.TestPattern{s, a, +p, +h, e1, of}:
      %Equal.sym(S.Judgment, j, S.is_test{s, a, A.expr_pattern{p}}, of) : Met(_)
      m_test_pattern(p, s, a, h, complete(S.are_valid{S.readings(p, s)}, e1))
    case S.NoTypes{s, a, of}:
      %Equal.sym(S.Judgment, j, S.have_types{s, a, Nil{}, Nil{}}, of) : Met(_)
      {==}
    case S.MoreTypes{s, a, e, +es, t, ts, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.have_types{s, a, e <> es, t <> ts}, of) : Met(_)
      MoreMet{t, ts, {==}, complete(S.has_type{s, a, e, t}, e1), complete(S.have_types{s, a, es, ts}, e2)}
    case S.NoReadings{of}:
      %Equal.sym(S.Judgment, j, S.are_valid{Nil{}}, of) : Met(_)
      Unit{}
    case S.ValueReading{s, a, e, t, rs, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.are_valid{S.as_value{s, a, e} <> rs}, of) : Met(_)
      (SomeValue{t, complete(S.has_type{s, a, e, t}, e1)}, complete(S.are_valid{rs}, e2))
    case S.TestReading{s, a, e, rs, e1, e2, of}:
      %Equal.sym(S.Judgment, j, S.are_valid{S.as_test{s, a, e} <> rs}, of) : Met(_)
      (complete(S.is_test{s, a, e}, e1), complete(S.are_valid{rs}, e2))

# --- The laws ------------------------------------------------------------------------------------

def L.check_sound(e, s, a, t, h):
  sound(Some{e}, s, SEM.read_value{}, a, t, h)

def L.test_sound(e, s, a, t, h):
  snd_test(e, s, a, t, tested(e, s, a, t, +rd => u => q => sound(Some{e}, s, rd, a, u, q), h))

def L.check_complete(e, s, a, t, h):
  read(s, a, e, t, complete(S.has_type{s, a, e, t}, h))

def L.test_complete(e, s, a, h):
  complete(S.is_test{s, a, e}, h)

# an answer is not both an error and ok
def refused(-r: Ans(), -error: R.CypherRuntimeError, -t: ST.SType, h: {r == R.eval_error{error} : R.CypherEval<ST.SType>}, g: {r == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> Empty:
  no_error(Empty, error, t, Equal.trans(R.CypherEval<ST.SType>, R.eval_error{error}, r, R.eval_ok{t}, Equal.sym(R.CypherEval<ST.SType>, r, R.eval_error{error}, h), g))

def L.reject_right(e, s, a, t, error, h, v):
  refused(SEM.sx(Some{e}, s, SEM.read_value{}, a), error, t, h, read(s, a, e, t, complete(S.has_type{s, a, e, t}, v)))

def L.reject_test_right(e, s, a, error, h, v):
  refused(SEM.sx_test(SEM.sx(Some{e}, s, SEM.read_test{}, a)), error, ST.st_bool{}, h, complete(S.is_test{s, a, e}, v))

def L.one_type(e, s, a, t, u, h, k):
  ok_inj(t, u, Equal.trans(R.CypherEval<ST.SType>, R.eval_ok{t}, SEM.sx(Some{e}, s, SEM.read_value{}, a), R.eval_ok{u}, Equal.sym(R.CypherEval<ST.SType>, SEM.sx(Some{e}, s, SEM.read_value{}, a), R.eval_ok{t}, read(s, a, e, t, complete(S.has_type{s, a, e, t}, h))), read(s, a, e, u, complete(S.has_type{s, a, e, u}, k))))
