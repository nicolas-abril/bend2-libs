# The proof of SpecValidLaws.bend: the static check decides the rules of
# SpecValid.bend. Soundness follows the check's recursion (each accepted part
# gives the rule's premise); completeness follows the derivation.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Tokens.bend as T
import ./StaticTypes.bend as ST
import ./SpecStatic.bend as S
import ./ProcedureEval.bend as PE
import ./Semantic.bend as SEM
import ./SpecStaticLaws.bend as SL
import ./SpecStaticProof.bend as SP
import ./SpecValid.bend as SV
import ./SpecValidLaws.bend as L

def Scope() -> Data:
  List<&2, ST.SVar>

# --- Answers ---------------------------------------------------------------------------

def is_ok(X: Data, r: R.CypherEval<X>) -> Type:
  match r:
    case R.eval_ok{_}:
      Unit
    case R.eval_error{_}:
      Empty

def no_err(-X: Data, -P: Type, -e: R.CypherRuntimeError, -x: X, h: {R.eval_error{e} == R.eval_ok{x} : R.CypherEval<X>}) -> P:
  Empty.absurd(P, (%Equal.sym(R.CypherEval<X>, R.eval_error{e}, R.eval_ok{x}, h) : is_ok(X, _); Unit{}))

def ok_val(X: Data, d: X, r: R.CypherEval<X>) -> X:
  match r:
    case R.eval_ok{x}:
      x
    case R.eval_error{_}:
      d

def ok_inj(-X: Data, -u: X, -t: X, h: {R.eval_ok{u} == R.eval_ok{t} : R.CypherEval<X>}) -> {u == t : X}:
  Equal.cong(R.CypherEval<X>, X, r => ok_val(X, u, r), R.eval_ok{u}, R.eval_ok{t}, h)

# r then f, accepted: both parts are
def rbind_k(X: Data, Y: Data, r: R.CypherEval<X>, -f: X -> R.CypherEval<Y>, -out: Y, -P: Type, h: {SEM.rbind(X, Y, r, f) == R.eval_ok{out} : R.CypherEval<Y>}, k: @u: X -> @hr: {r == R.eval_ok{u} : R.CypherEval<X>} -> @hf: {f(u) == R.eval_ok{out} : R.CypherEval<Y>} -> P) -> P:
  match r:
    case R.eval_error{e}:
      no_err(Y, P, e, out, h)
    case R.eval_ok{u}:
      k(u, {==}, h)

# a condition, then a, else an error: accepted, the condition held
def pick_ok_k(X: Data, c: Bool, -a: R.CypherEval<X>, -e: R.CypherRuntimeError, -out: X, -P: Type, h: {Bool.pick(R.CypherEval<X>, c, a, R.eval_error{e}) == R.eval_ok{out} : R.CypherEval<X>}, k: @hc: {c == True{} : Bool} -> @ha: {a == R.eval_ok{out} : R.CypherEval<X>} -> P) -> P:
  match c:
    case True{}:
      k({==}, h)
    case False{}:
      no_err(X, P, e, out, h)

# a condition, then an error, else b
def pick_err_k(X: Data, c: Bool, -e: R.CypherRuntimeError, -b: R.CypherEval<X>, -out: X, -P: Type, h: {Bool.pick(R.CypherEval<X>, c, R.eval_error{e}, b) == R.eval_ok{out} : R.CypherEval<X>}, k: @hc: {c == False{} : Bool} -> @hb: {b == R.eval_ok{out} : R.CypherEval<X>} -> P) -> P:
  match c:
    case True{}:
      no_err(X, P, e, out, h)
    case False{}:
      k({==}, h)

# f at a is ok, a and b equal: f at b is
def at_k(A: Data, X: Data, -f: A -> R.CypherEval<X>, -a: A, -b: A, -out: X, ha: {a == b : A}, h: {f(a) == R.eval_ok{out} : R.CypherEval<X>}) -> {f(b) == R.eval_ok{out} : R.CypherEval<X>}:
  Equal.trans(R.CypherEval<X>, f(b), f(a), R.eval_ok{out}, Equal.cong(A, R.CypherEval<X>, f, b, a, Equal.sym(A, a, b, ha)), h)

# r is ok with a, a is b: r is ok with b
def ok_eq(X: Data, -r: R.CypherEval<X>, -a: X, -b: X, h: {r == R.eval_ok{a} : R.CypherEval<X>}, e: {a == b : X}) -> {r == R.eval_ok{b} : R.CypherEval<X>}:
  %e : {r == R.eval_ok{_} : R.CypherEval<X>}
  h

# --- The names of a pattern ---------------------------------------------------------------

def BindsIH(-mode: SEM.SMode, -rest: List<&2, SEM.SBind>, -l: List<&2, String>) -> Type:
  @u: Scope() -> @out: Scope() -> @h: {SEM.bind_go(rest, mode, u, l) == R.eval_ok{out} : R.CypherEval<Scope()>} -> SV.Rule<SV.binds{u, mode, rest, l, out}>

def node_sound(found: Maybe<&2, ST.SType>, +mode: SEM.SMode, +x: String, +d: Bool, +one: Bool, +s: Scope(), +rest: List<&2, SEM.SBind>, +l: List<&2, String>, +out: Scope(), +u: Scope(),
  hf: {ST.scope_get(x, s) == found : Maybe<&2, ST.SType>},
  hu: {SEM.bind_node(found, mode, x, d, one, s) == R.eval_ok{u} : R.CypherEval<Scope()>},
  hb: {SEM.bind_go(rest, mode, u, l) == R.eval_ok{out} : R.CypherEval<Scope()>},
  ih: BindsIH(mode, rest, l)
) -> SV.Rule<SV.binds{s, mode, SEM.sb_node{x, d, one} <> rest, l, out}>:
  match found:
    case None{}:
      SV.NodeNew{s, mode, x, d, one, rest, l, out, hf, ih(ST.svar{x, ST.st_node{}} <> s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, mode, z, l), u, ST.svar{x, ST.st_node{}} <> s, out, Equal.sym(Scope(), ST.svar{x, ST.st_node{}} <> s, u, ok_inj(Scope(), ST.svar{x, ST.st_node{}} <> s, u, hu)), hb)), {==}}
    case Some{+t}:
      match mode:
        case SEM.smode_match{}:
          pick_ok_k(Scope(), ST.holds_node(t), R.eval_ok{s}, SEM.serr("VariableTypeConflict"), u, SV.Rule<SV.binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out}>, hu, hc => ha =>
            SV.NodeMatched{s, x, d, one, t, rest, l, out, hf, hc, ih(s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, SEM.smode_match{}, z, l), u, s, out, Equal.sym(Scope(), s, u, ok_inj(Scope(), s, u, ha)), hb)), {==}})
        case SEM.smode_create{}:
          pick_err_k(Scope(), Bool.or(d, one), SEM.serr("VariableAlreadyBound"), SEM.bind_existing(ST.holds_node(t), s), u, SV.Rule<SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}>, hu, hd => hu2 =>
            pick_ok_k(Scope(), ST.holds_node(t), R.eval_ok{s}, SEM.serr("VariableTypeConflict"), u, SV.Rule<SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}>, hu2, hc => ha =>
              SV.NodeLinked{s, x, d, one, t, rest, l, out, hf, hd, hc, ih(s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, SEM.smode_create{}, z, l), u, s, out, Equal.sym(Scope(), s, u, ok_inj(Scope(), s, u, ha)), hb)), {==}}))

def rel_sound(found: Maybe<&2, ST.SType>, +mode: SEM.SMode, +v: Bool, lf: Bool, +x: String, +s: Scope(), +rest: List<&2, SEM.SBind>, +l: List<&2, String>, +out: Scope(), +u: Scope(),
  hf: {ST.scope_get(x, s) == found : Maybe<&2, ST.SType>},
  hl: {List.contains(~String, ~String.eq, l, x) == lf : Bool},
  hu: {SEM.bind_rel(found, mode, x, v, lf, s) == R.eval_ok{u} : R.CypherEval<Scope()>},
  hb: {SEM.bind_go(rest, mode, u, x <> l) == R.eval_ok{out} : R.CypherEval<Scope()>},
  ih: BindsIH(mode, rest, x <> l)
) -> SV.Rule<SV.binds{s, mode, SEM.sb_rel{x, v} <> rest, l, out}>:
  match found:
    case None{}:
      SV.RelNew{s, mode, x, v, rest, l, out, hf, ih(ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, mode, z, x <> l), u, ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, out, Equal.sym(Scope(), ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, u, ok_inj(Scope(), ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, u, hu)), hb)), {==}}
    case Some{+t}:
      match mode:
        case SEM.smode_match{}:
          match v:
            case True{}:
              pick_ok_k(Scope(), ST.holds_rels(t), R.eval_ok{s}, SEM.serr("VariableTypeConflict"), u, SV.Rule<SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, True{}} <> rest, l, out}>, hu, hc => ha =>
                SV.RelsMatched{s, x, t, rest, l, out, hf, hc, ih(s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, SEM.smode_match{}, z, x <> l), u, s, out, Equal.sym(Scope(), s, u, ok_inj(Scope(), s, u, ha)), hb)), {==}})
            case False{}:
              match lf:
                case True{}:
                  no_err(Scope(), SV.Rule<SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out}>, SEM.serr("RelationshipUniquenessViolation"), u, hu)
                case False{}:
                  pick_ok_k(Scope(), ST.holds_rel(t), R.eval_ok{s}, SEM.serr("VariableTypeConflict"), u, SV.Rule<SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out}>, hu, hc => ha =>
                    SV.RelMatched{s, x, t, rest, l, out, hf, hl, hc, ih(s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, SEM.smode_match{}, z, x <> l), u, s, out, Equal.sym(Scope(), s, u, ok_inj(Scope(), s, u, ha)), hb)), {==}})
        case SEM.smode_create{}:
          no_err(Scope(), SV.Rule<SV.binds{s, SEM.smode_create{}, SEM.sb_rel{x, v} <> rest, l, out}>, SEM.serr("VariableAlreadyBound"), u, hu)

def path_sound(found: Maybe<&2, ST.SType>, +mode: SEM.SMode, +x: String, +s: Scope(), +rest: List<&2, SEM.SBind>, +l: List<&2, String>, +out: Scope(), +u: Scope(),
  hf: {ST.scope_get(x, s) == found : Maybe<&2, ST.SType>},
  hu: {SEM.bind_path(x, found, s) == R.eval_ok{u} : R.CypherEval<Scope()>},
  hb: {SEM.bind_go(rest, mode, u, l) == R.eval_ok{out} : R.CypherEval<Scope()>},
  ih: BindsIH(mode, rest, l)
) -> SV.Rule<SV.binds{s, mode, SEM.sb_path{x} <> rest, l, out}>:
  match found:
    case None{}:
      SV.PathNew{s, mode, x, rest, l, out, hf, ih(ST.svar{x, ST.st_path{}} <> s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, mode, z, l), u, ST.svar{x, ST.st_path{}} <> s, out, Equal.sym(Scope(), ST.svar{x, ST.st_path{}} <> s, u, ok_inj(Scope(), ST.svar{x, ST.st_path{}} <> s, u, hu)), hb)), {==}}
    case Some{t}:
      no_err(Scope(), SV.Rule<SV.binds{s, mode, SEM.sb_path{x} <> rest, l, out}>, SEM.serr("VariableAlreadyBound"), u, hu)

def binds_sound(items: List<&2, SEM.SBind>, +mode: SEM.SMode, +s: Scope(), +l: List<&2, String>, +out: Scope(), h: {SEM.bind_go(items, mode, s, l) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.binds{s, mode, items, l, out}>:
  match items:
    case Nil{}:
      SV.BindEnd{s, mode, l, Equal.cong(Scope(), SV.Judgment, z => SV.binds{s, mode, Nil{}, l, z}, out, s, Equal.sym(Scope(), s, out, ok_inj(Scope(), s, out, h)))}
    case SEM.sb_node{+x, +d, +one} <> +rest:
      rbind_k(Scope(), Scope(), SEM.bind_node(ST.scope_get(x, s), mode, x, d, one, s), next => SEM.bind_go(rest, mode, next, l), out, SV.Rule<SV.binds{s, mode, SEM.sb_node{x, d, one} <> rest, l, out}>, h, u => hu => hb =>
        node_sound(ST.scope_get(x, s), mode, x, d, one, s, rest, l, out, u, {==}, hu, hb, u2 => o2 => h2 => binds_sound(rest, mode, u2, l, o2, h2)))
    case SEM.sb_rel{+x, +v} <> +rest:
      rbind_k(Scope(), Scope(), SEM.bind_rel(ST.scope_get(x, s), mode, x, v, List.contains(~String, ~String.eq, l, x), s), next => SEM.bind_go(rest, mode, next, x <> l), out, SV.Rule<SV.binds{s, mode, SEM.sb_rel{x, v} <> rest, l, out}>, h, u => hu => hb =>
        rel_sound(ST.scope_get(x, s), mode, v, List.contains(~String, ~String.eq, l, x), x, s, rest, l, out, u, {==}, {==}, hu, hb, u2 => o2 => h2 => binds_sound(rest, mode, u2, x <> l, o2, h2)))
    case SEM.sb_path{+x} <> +rest:
      rbind_k(Scope(), Scope(), SEM.bind_path(x, ST.scope_get(x, s), s), next => SEM.bind_go(rest, mode, next, l), out, SV.Rule<SV.binds{s, mode, SEM.sb_path{x} <> rest, l, out}>, h, u => hu => hb =>
        path_sound(ST.scope_get(x, s), mode, x, s, rest, l, out, u, {==}, hu, hb, u2 => o2 => h2 => binds_sound(rest, mode, u2, l, o2, h2)))

# --- Truths ----------------------------------------------------------------------------------

def is_true(b: Bool) -> Type:
  match b:
    case True{}:
      Unit
    case False{}:
      Empty

def is_some(m: Maybe<&2, ST.SType>) -> Type:
  match m:
    case Some{_}:
      Unit
    case None{}:
      Empty

def ft(-P: Type, h: {False{} == True{} : Bool}) -> P:
  Empty.absurd(P, (%Equal.sym(Bool, False{}, True{}, h) : is_true(_); Unit{}))

def tf(-P: Type, h: {True{} == False{} : Bool}) -> P:
  ft(P, Equal.sym(Bool, True{}, False{}, h))

# --- Scopes ------------------------------------------------------------------------------------

def has_none_go(c: Bool, -ty: ST.SType, +x: String, +rest: Scope(), h: {Bool.or(c, SEM.scope_has(x, rest)) == False{} : Bool}, ih: @h2: {SEM.scope_has(x, rest) == False{} : Bool} -> {ST.scope_get(x, rest) == None{} : Maybe<&2, ST.SType>}) -> {Bool.pick(Maybe<&2, ST.SType>, c, Some{ty}, ST.scope_get(x, rest)) == None{} : Maybe<&2, ST.SType>}:
  match c:
    case True{}:
      tf({Some{ty} == None{} : Maybe<&2, ST.SType>}, h)
    case False{}:
      ih(h)

# a name the scope does not have is not in it
def has_none(+x: String, s: Scope(), h: {SEM.scope_has(x, s) == False{} : Bool}) -> {ST.scope_get(x, s) == None{} : Maybe<&2, ST.SType>}:
  match s:
    case Nil{}:
      {==}
    case ST.svar{key, ty} <> +rest:
      has_none_go(String.eq(key, x), ty, x, rest, h, h2 => has_none(x, rest, h2))

def none_has_go(c: Bool, -ty: ST.SType, +x: String, +rest: Scope(), h: {Bool.pick(Maybe<&2, ST.SType>, c, Some{ty}, ST.scope_get(x, rest)) == None{} : Maybe<&2, ST.SType>}, ih: @h2: {ST.scope_get(x, rest) == None{} : Maybe<&2, ST.SType>} -> {SEM.scope_has(x, rest) == False{} : Bool}) -> {Bool.or(c, SEM.scope_has(x, rest)) == False{} : Bool}:
  match c:
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, (%h : is_some(_); Unit{}))
    case False{}:
      ih(h)

def none_has(+x: String, s: Scope(), h: {ST.scope_get(x, s) == None{} : Maybe<&2, ST.SType>}) -> {SEM.scope_has(x, s) == False{} : Bool}:
  match s:
    case Nil{}:
      {==}
    case ST.svar{key, ty} <> +rest:
      none_has_go(String.eq(key, x), ty, x, rest, h, h2 => none_has(x, rest, h2))

# --- WHERE, and an answer whose value is dropped ------------------------------------------------

def where_sound(+s: Scope(), m: Maybe<&2, A.CypherExpr>, +t: ST.SType, h: {SEM.where_check(s, m) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> SV.Where(s, m):
  match m:
    case None{}:
      Unit{}
    case Some{e}:
      SL.test_sound(e, s, ST.sagg_forbidden{}, t, h)

def where_complete(+s: Scope(), m: Maybe<&2, A.CypherExpr>, w: SV.Where(s, m)) -> {SEM.where_check(s, m) == R.eval_ok{ST.st_bool{}} : R.CypherEval<ST.SType>}:
  match m:
    case None{}:
      {==}
    case Some{e}:
      SL.test_complete(e, s, ST.sagg_forbidden{}, w)

# after_type(r, s) accepted: r is, and the scope is s
def after_k(r: R.CypherEval<ST.SType>, -s: Scope(), -out: Scope(), -P: Type, h: {SEM.after_type(r, s) == R.eval_ok{out} : R.CypherEval<Scope()>}, k: @t: ST.SType -> @hr: {r == R.eval_ok{t} : R.CypherEval<ST.SType>} -> @hs: {s == out : Scope()} -> P) -> P:
  match r:
    case R.eval_error{e}:
      no_err(Scope(), P, e, out, h)
    case R.eval_ok{t}:
      k(t, {==}, ok_inj(Scope(), s, out, h))

# a judgment's place, rewritten
def jeq(X: Data, -f: X -> SV.Judgment, -a: X, -b: X, h: {a == b : X}, d: SV.Rule<f(a)>) -> SV.Rule<f(b)>:
  %h : SV.Rule<f(_)>
  d

# a judgment's last place, rewritten
def out_eq(-f: Scope() -> SV.Judgment, -a: Scope(), -b: Scope(), h: {a == b : Scope()}, d: SV.Rule<f(a)>) -> SV.Rule<f(b)>:
  %h : SV.Rule<f(_)>
  d

# --- Updates ---------------------------------------------------------------------------------

def creat_step(a: Bool, r: Bool, c: Bool, d: Bool, dd: Bool, ha: {a == True{} : Bool}, hr: {r == False{} : Bool}, hc: {c == True{} : Bool}, hd: {Bool.and(d, Bool.not(dd)) == False{} : Bool}) -> {Bool.and(a, Bool.and(Bool.or(Bool.not(d), dd), Bool.and(Bool.not(r), c))) == True{} : Bool}:
  match a:
    case False{}:
      ft({False{} == True{} : Bool}, ha)
    case True{}:
      match r:
        case True{}:
          tf({Bool.and(Bool.or(Bool.not(d), dd), False{}) == True{} : Bool}, hr)
        case False{}:
          match c:
            case False{}:
              ft({Bool.and(Bool.or(Bool.not(d), dd), False{}) == True{} : Bool}, hc)
            case True{}:
              match d:
                case False{}:
                  {==}
                case True{}:
                  match dd:
                    case True{}:
                      {==}
                    case False{}:
                      tf({False{} == True{} : Bool}, hd)

# the relationships CREATE / MERGE accepts are creatable
def creat_sound(rels: List<&2, A.CypherRelationshipPattern>, +d: Bool, b: Bool, h: {SEM.check_update_rels(d, rels) == R.eval_ok{b} : R.CypherEval<Bool>}) -> {SV.creatable(d, rels) == True{} : Bool}:
  match rels:
    case Nil{}:
      {==}
    case A.cypher_relationship_pattern{+dir, x, +kinds, +range, pr, w} <> +rest:
      pick_ok_k(Bool, SEM.kinds_single(kinds), Bool.pick(R.CypherEval<Bool>, Bool.and(d, Bool.not(SEM.direction_directed(dir))), R.eval_error{SEM.serr("RequiresDirectedRelationship")}, Bool.pick(R.CypherEval<Bool>, SEM.range_is_variable(range), R.eval_error{SEM.serr("CreatingVarLength")}, SEM.check_update_rels(d, rest))), SEM.serr("NoSingleRelationshipType"), b, {SV.creatable(d, A.cypher_relationship_pattern{dir, x, kinds, range, pr, w} <> rest) == True{} : Bool}, h, hk => h2 =>
        pick_err_k(Bool, Bool.and(d, Bool.not(SEM.direction_directed(dir))), SEM.serr("RequiresDirectedRelationship"), Bool.pick(R.CypherEval<Bool>, SEM.range_is_variable(range), R.eval_error{SEM.serr("CreatingVarLength")}, SEM.check_update_rels(d, rest)), b, {SV.creatable(d, A.cypher_relationship_pattern{dir, x, kinds, range, pr, w} <> rest) == True{} : Bool}, h2, hd => h3 =>
          pick_err_k(Bool, SEM.range_is_variable(range), SEM.serr("CreatingVarLength"), SEM.check_update_rels(d, rest), b, {SV.creatable(d, A.cypher_relationship_pattern{dir, x, kinds, range, pr, w} <> rest) == True{} : Bool}, h3, hr => h4 =>
            creat_step(SEM.kinds_single(kinds), SEM.range_is_variable(range), SV.creatable(d, rest), d, SEM.direction_directed(dir), hk, hr, creat_sound(rest, d, b, h4), hd))))

def CB(a: Bool, d: Bool, dd: Bool, r: Bool, x: R.CypherEval<Bool>, e1: R.CypherRuntimeError, e2: R.CypherRuntimeError, e3: R.CypherRuntimeError) -> Type:
  {Bool.pick(R.CypherEval<Bool>, a, Bool.pick(R.CypherEval<Bool>, Bool.and(d, Bool.not(dd)), R.eval_error{e1}, Bool.pick(R.CypherEval<Bool>, r, R.eval_error{e2}, x)), R.eval_error{e3}) == R.eval_ok{True{}} : R.CypherEval<Bool>}

def creat_back(a: Bool, d: Bool, dd: Bool, r: Bool, c: Bool, -x: R.CypherEval<Bool>, -e1: R.CypherRuntimeError, -e2: R.CypherRuntimeError, -e3: R.CypherRuntimeError, h: {Bool.and(a, Bool.and(Bool.or(Bool.not(d), dd), Bool.and(Bool.not(r), c))) == True{} : Bool}, ih: @hc: {c == True{} : Bool} -> {x == R.eval_ok{True{}} : R.CypherEval<Bool>}) -> CB(a, d, dd, r, x, e1, e2, e3):
  match a:
    case False{}:
      ft(CB(False{}, d, dd, r, x, e1, e2, e3), h)
    case True{}:
      match d:
        case False{}:
          match r:
            case True{}:
              ft(CB(True{}, False{}, dd, True{}, x, e1, e2, e3), h)
            case False{}:
              ih(h)
        case True{}:
          match dd:
            case False{}:
              ft(CB(True{}, True{}, False{}, r, x, e1, e2, e3), h)
            case True{}:
              match r:
                case True{}:
                  ft(CB(True{}, True{}, True{}, True{}, x, e1, e2, e3), h)
                case False{}:
                  ih(h)

def creat_complete(rels: List<&2, A.CypherRelationshipPattern>, +d: Bool, h: {SV.creatable(d, rels) == True{} : Bool}) -> {SEM.check_update_rels(d, rels) == R.eval_ok{True{}} : R.CypherEval<Bool>}:
  match rels:
    case Nil{}:
      {==}
    case A.cypher_relationship_pattern{+dir, x, +kinds, +range, pr, w} <> +rest:
      creat_back(SEM.kinds_single(kinds), d, SEM.direction_directed(dir), SEM.range_is_variable(range), SV.creatable(d, rest), SEM.check_update_rels(d, rest), SEM.serr("RequiresDirectedRelationship"), SEM.serr("CreatingVarLength"), SEM.serr("NoSingleRelationshipType"), h, hc => creat_complete(rest, d, hc))

# --- DELETE ---------------------------------------------------------------------------------------

def deletes_sound(+s: Scope(), es: List<&2, A.CypherExpr>, +t: ST.SType, h: {SEM.delete_check(s, es) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> SV.Rule<SV.deletes{s, es}>:
  match es:
    case Nil{}:
      SV.DeleteEnd{s, {==}}
    case +e <> +rest:
      SP.bind_k(SEM.sx_value(s, ST.sagg_forbidden{}, e), t1 => SEM.sbind(SEM.delete_type(t1), t2 => SEM.delete_check(s, rest)), t, SV.Rule<SV.deletes{s, e <> rest}>, h, +u => hr => hf =>
        SP.bind_k(SEM.delete_type(u), t2 => SEM.delete_check(s, rest), t, SV.Rule<SV.deletes{s, e <> rest}>, hf, u2 => hr2 => hf2 =>
          pick_ok_k(ST.SType, ST.deletable(u), R.eval_ok{u}, SEM.serr("InvalidArgumentType"), u2, SV.Rule<SV.deletes{s, e <> rest}>, hr2, hc => ha =>
            SV.DeleteOne{s, e, rest, u, SL.check_sound(e, s, ST.sagg_forbidden{}, u, hr), hc, deletes_sound(s, rest, t, hf2), {==}})))

# --- Updates -------------------------------------------------------------------------------------

def create_k(+s: Scope(), +d: Bool, +p: A.CypherPattern, +out: Scope(), -P: Type, h: {SEM.sc_create(s, d, p) == R.eval_ok{out} : R.CypherEval<Scope()>}, k: @t: ST.SType -> @e1: SV.Rule<SV.binds{s, SEM.smode_create{}, SEM.pattern_binds(p), Nil{}, out}> -> @hc: {SV.creatable(d, SEM.pattern_rels(p)) == True{} : Bool} -> @e2: S.HasType(out, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}, t) -> P) -> P:
  rbind_k(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_create{}, s, Nil{}), +next => SEM.rbind(Bool, Scope(), SEM.check_update_rels(d, SEM.pattern_rels(p)), ok => SEM.after_type(SEM.sx_value(next, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}), next)), out, P, h, +u => hu => hf =>
    rbind_k(Bool, Scope(), SEM.check_update_rels(d, SEM.pattern_rels(p)), ok => SEM.after_type(SEM.sx_value(u, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}), u), out, P, hf, +b => hb => ha =>
      after_k(SEM.sx_value(u, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}), u, out, P, ha, +t => ht => +hs =>
        k(t, out_eq(z => SV.binds{s, SEM.smode_create{}, SEM.pattern_binds(p), Nil{}, z}, u, out, hs, binds_sound(SEM.pattern_binds(p), SEM.smode_create{}, s, Nil{}, u, hu)), creat_sound(SEM.pattern_rels(p), d, b, hb),
          SL.check_sound(A.expr_list{SEM.pattern_exprs(p)}, out, ST.sagg_forbidden{}, t, at_k(Scope(), ST.SType, z => SEM.sx_value(z, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}), u, out, t, hs, ht)))))) 

def is_foreach(u: A.CypherUpdatingClause) -> Bool:
  match u:
    case A.clause_foreach{_, _, _}:
      True{}
    case _:
      False{}

# an update that is no FOREACH, accepted
def one_sound(+s: Scope(), +u: A.CypherUpdatingClause, +out: Scope(), nf: {is_foreach(u) == False{} : Bool}, h: {SEM.su_one(s, u) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.update{s, u, out}>:
  match u:
    case A.clause_create{+p}:
      create_k(s, True{}, p, out, SV.Rule<SV.update{s, A.clause_create{p}, out}>, h, t => e1 => hc => e2 =>
        SV.Create{s, p, out, t, e1, hc, e2, {==}})
    case A.clause_merge{+p, +actions}:
      rbind_k(Scope(), Scope(), SEM.sc_create(s, False{}, p), +next => SEM.after_type(SEM.sx_value(next, ST.sagg_forbidden{}, A.expr_list{SEM.merge_action_exprs(actions)}), next), out, SV.Rule<SV.update{s, A.clause_merge{p, actions}, out}>, h, +v => hv => hf =>
        after_k(SEM.sx_value(v, ST.sagg_forbidden{}, A.expr_list{SEM.merge_action_exprs(actions)}), v, out, SV.Rule<SV.update{s, A.clause_merge{p, actions}, out}>, hf, +w => hw => +hs =>
          create_k(s, False{}, p, out, SV.Rule<SV.update{s, A.clause_merge{p, actions}, out}>, ok_eq(Scope(), SEM.sc_create(s, False{}, p), v, out, hv, hs), t => e1 => hc => e2 =>
            SV.Merge{s, p, actions, out, t, w, e1, hc, e2, SL.check_sound(A.expr_list{SEM.merge_action_exprs(actions)}, out, ST.sagg_forbidden{}, w, at_k(Scope(), ST.SType, z => SEM.sx_value(z, ST.sagg_forbidden{}, A.expr_list{SEM.merge_action_exprs(actions)}), v, out, w, hs, hw)), {==}})))
    case A.clause_set{+items}:
      after_k(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_list{SEM.set_item_exprs(items)}), s, out, SV.Rule<SV.update{s, A.clause_set{items}, out}>, h, +t => ht => +hs =>
        out_eq(z => SV.update{s, A.clause_set{items}, z}, s, out, hs, SV.Set{s, items, t, SL.check_sound(A.expr_list{SEM.set_item_exprs(items)}, s, ST.sagg_forbidden{}, t, ht), {==}}))
    case A.clause_remove{+items}:
      after_k(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_list{SEM.remove_item_exprs(items)}), s, out, SV.Rule<SV.update{s, A.clause_remove{items}, out}>, h, +t => ht => +hs =>
        out_eq(z => SV.update{s, A.clause_remove{items}, z}, s, out, hs, SV.Remove{s, items, t, SL.check_sound(A.expr_list{SEM.remove_item_exprs(items)}, s, ST.sagg_forbidden{}, t, ht), {==}}))
    case A.clause_delete{+detach, +es}:
      after_k(SEM.delete_check(s, es), s, out, SV.Rule<SV.update{s, A.clause_delete{detach, es}, out}>, h, +t => ht => +hs =>
        out_eq(z => SV.update{s, A.clause_delete{detach, es}, z}, s, out, hs, SV.Delete{s, detach, es, deletes_sound(s, es, t, ht), {==}}))
    case A.clause_foreach{x, e, us}:
      tf(SV.Rule<SV.update{s, A.clause_foreach{x, e, us}, out}>, nf)

def updates_sound(us: List<&2, A.CypherUpdatingClause>, +s: Scope(), +out: Scope(), h: {SEM.su_updates(us, s) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.updates{s, us, out}>:
  match us:
    case Nil{}:
      out_eq(z => SV.updates{s, Nil{}, z}, s, out, ok_inj(Scope(), s, out, h), SV.UpdatesEnd{s, {==}})
    case A.clause_foreach{+x, +e, +inner} <> +rest:
      rbind_k(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, e), tl => SEM.rbind(Scope(), Scope(), SEM.su_updates(inner, ST.svar{x, ST.st_elem(tl)} <> s), inside => SEM.su_updates(rest, s)), out, SV.Rule<SV.updates{s, A.clause_foreach{x, e, inner} <> rest, out}>, h, +t => ht => h2 =>
        rbind_k(Scope(), Scope(), SEM.su_updates(inner, ST.svar{x, ST.st_elem(t)} <> s), inside => SEM.su_updates(rest, s), out, SV.Rule<SV.updates{s, A.clause_foreach{x, e, inner} <> rest, out}>, h2, +io => hi => h3 =>
          SV.UpdatesMore{s, A.clause_foreach{x, e, inner}, rest, s, out, SV.Foreach{s, x, e, inner, t, io, SL.check_sound(e, s, ST.sagg_forbidden{}, t, ht), updates_sound(inner, ST.svar{x, ST.st_elem(t)} <> s, io, hi), {==}}, updates_sound(rest, s, out, h3), {==}}))
    case A.clause_create{+p} <> +rest:
      rbind_k(Scope(), Scope(), SEM.su_one(s, A.clause_create{p}), next => SEM.su_updates(rest, next), out, SV.Rule<SV.updates{s, A.clause_create{p} <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.UpdatesMore{s, A.clause_create{p}, rest, s1, out, one_sound(s, A.clause_create{p}, s1, {==}, h1), updates_sound(rest, s1, out, h2), {==}})
    case A.clause_merge{+p, +actions} <> +rest:
      rbind_k(Scope(), Scope(), SEM.su_one(s, A.clause_merge{p, actions}), next => SEM.su_updates(rest, next), out, SV.Rule<SV.updates{s, A.clause_merge{p, actions} <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.UpdatesMore{s, A.clause_merge{p, actions}, rest, s1, out, one_sound(s, A.clause_merge{p, actions}, s1, {==}, h1), updates_sound(rest, s1, out, h2), {==}})
    case A.clause_set{+items} <> +rest:
      rbind_k(Scope(), Scope(), SEM.su_one(s, A.clause_set{items}), next => SEM.su_updates(rest, next), out, SV.Rule<SV.updates{s, A.clause_set{items} <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.UpdatesMore{s, A.clause_set{items}, rest, s1, out, one_sound(s, A.clause_set{items}, s1, {==}, h1), updates_sound(rest, s1, out, h2), {==}})
    case A.clause_delete{+detach, +es} <> +rest:
      rbind_k(Scope(), Scope(), SEM.su_one(s, A.clause_delete{detach, es}), next => SEM.su_updates(rest, next), out, SV.Rule<SV.updates{s, A.clause_delete{detach, es} <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.UpdatesMore{s, A.clause_delete{detach, es}, rest, s1, out, one_sound(s, A.clause_delete{detach, es}, s1, {==}, h1), updates_sound(rest, s1, out, h2), {==}})
    case A.clause_remove{+items} <> +rest:
      rbind_k(Scope(), Scope(), SEM.su_one(s, A.clause_remove{items}), next => SEM.su_updates(rest, next), out, SV.Rule<SV.updates{s, A.clause_remove{items} <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.UpdatesMore{s, A.clause_remove{items}, rest, s1, out, one_sound(s, A.clause_remove{items}, s1, {==}, h1), updates_sound(rest, s1, out, h2), {==}})


# --- Projections (below) and calls (below) ------------------------------------------------------

def columns_go(c: Bool, +s: Scope(), +item: A.CypherReturnItem, +rest: List<&2, A.CypherReturnItem>, +cols: Scope(),
  hc: {SEM.item_is_star(item) == c : Bool},
  h: {SEM.rbind(Scope(), Scope(), SEM.item_svar(c, s, item), head => SEM.rbind(Scope(), Scope(), SEM.items_svars(s, rest), more => R.eval_ok{List.append(&2, ST.SVar, head, more)})) == R.eval_ok{cols} : R.CypherEval<Scope()>},
  ih: @more: Scope() -> @hm: {SEM.items_svars(s, rest) == R.eval_ok{more} : R.CypherEval<Scope()>} -> SV.Rule<SV.columns{s, rest, more}>
) -> SV.Rule<SV.columns{s, item <> rest, cols}>:
  match c:
    case True{}:
      rbind_k(Scope(), Scope(), SEM.items_svars(s, rest), more => R.eval_ok{List.append(&2, ST.SVar, Nil{}, more)}, cols, SV.Rule<SV.columns{s, item <> rest, cols}>, h, +more => hm => he =>
        SV.ColumnStar{s, item, rest, cols, hc, ih(cols, ok_eq(Scope(), SEM.items_svars(s, rest), more, cols, hm, ok_inj(Scope(), more, cols, he))), {==}})
    case False{}:
      rbind_k(Scope(), Scope(), SEM.item_svar(False{}, s, item), head => SEM.rbind(Scope(), Scope(), SEM.items_svars(s, rest), more => R.eval_ok{List.append(&2, ST.SVar, head, more)}), cols, SV.Rule<SV.columns{s, item <> rest, cols}>, h, +head => hh => hf =>
        rbind_k(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_allowed{}, SEM.item_expr(item)), t => R.eval_ok{[ST.svar{SEM.item_column(item), t}]}, head, SV.Rule<SV.columns{s, item <> rest, cols}>, hh, +t => ht => +hhd =>
          rbind_k(Scope(), Scope(), SEM.items_svars(s, rest), more => R.eval_ok{List.append(&2, ST.SVar, head, more)}, cols, SV.Rule<SV.columns{s, item <> rest, cols}>, hf, +more => hm => he =>
            out_eq(z => SV.columns{s, item <> rest, z}, ST.svar{SEM.item_column(item), t} <> more, cols,
              Equal.trans(Scope(), ST.svar{SEM.item_column(item), t} <> more, List.append(&2, ST.SVar, head, more), cols,
                Equal.cong(Scope(), Scope(), z => List.append(&2, ST.SVar, z, more), [ST.svar{SEM.item_column(item), t}], head, ok_inj(Scope(), [ST.svar{SEM.item_column(item), t}], head, hhd)),
                ok_inj(Scope(), List.append(&2, ST.SVar, head, more), cols, he)),
              SV.ColumnOf{s, item, rest, t, more, hc, SL.check_sound(SEM.item_expr(item), s, ST.sagg_allowed{}, t, ht), ih(more, hm), {==}}))))

def columns_sound(+s: Scope(), items: List<&2, A.CypherReturnItem>, +cols: Scope(), h: {SEM.items_svars(s, items) == R.eval_ok{cols} : R.CypherEval<Scope()>}) -> SV.Rule<SV.columns{s, items, cols}>:
  match items:
    case Nil{}:
      out_eq(z => SV.columns{s, Nil{}, z}, Nil{}, cols, ok_inj(Scope(), Nil{}, cols, h), SV.ColumnsEnd{s, {==}})
    case +item <> +rest:
      columns_go(SEM.item_is_star(item), s, item, rest, cols, {==}, h, more => hm => columns_sound(s, rest, more, hm))

def orders_sound(+s: Scope(), +pairs: List<&2, SEM.SPair>, +keys: List<&2, String>, +g: Bool, es: List<&2, A.CypherExpr>, +t: ST.SType, h: {SEM.order_check(s, pairs, keys, g, es) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> SV.Rule<SV.orders{s, pairs, keys, g, es}>:
  match es:
    case Nil{}:
      SV.OrdersEnd{s, pairs, keys, g, {==}}
    case +e <> +rest:
      pick_err_k(ST.SType, Bool.and(Bool.not(g), SEM.expr_has_aggregate(e)), SEM.serr("InvalidAggregation"), SEM.sbind(SEM.sx_value(s, Bool.pick(ST.SAgg, g, ST.sagg_allowed{}, ST.sagg_forbidden{}), SEM.rewrite_projected(e, pairs, True{})), t1 => Bool.pick(R.CypherEval<ST.SType>, Bool.or(Bool.not(g), SEM.grouping_ok(keys, e)), SEM.order_check(s, pairs, keys, g, rest), R.eval_error{SEM.serr("AmbiguousAggregationExpression")})), t, SV.Rule<SV.orders{s, pairs, keys, g, e <> rest}>, h, h1 => h2 =>
        SP.bind_k(SEM.sx_value(s, Bool.pick(ST.SAgg, g, ST.sagg_allowed{}, ST.sagg_forbidden{}), SEM.rewrite_projected(e, pairs, True{})), t1 => Bool.pick(R.CypherEval<ST.SType>, Bool.or(Bool.not(g), SEM.grouping_ok(keys, e)), SEM.order_check(s, pairs, keys, g, rest), R.eval_error{SEM.serr("AmbiguousAggregationExpression")}), t, SV.Rule<SV.orders{s, pairs, keys, g, e <> rest}>, h2, +u => hu => h3 =>
          pick_ok_k(ST.SType, Bool.or(Bool.not(g), SEM.grouping_ok(keys, e)), SEM.order_check(s, pairs, keys, g, rest), SEM.serr("AmbiguousAggregationExpression"), t, SV.Rule<SV.orders{s, pairs, keys, g, e <> rest}>, h3, hg => h4 =>
            SV.OrderOne{s, pairs, keys, g, e, rest, u, h1, SL.check_sound(SEM.rewrite_projected(e, pairs, True{}), s, SV.agg_flag(g), u, hu), hg, orders_sound(s, pairs, keys, g, rest, t, h4), {==}})))

def pwhere_sound(+s: Scope(), +pairs: List<&2, SEM.SPair>, w: Maybe<&2, A.CypherExpr>, +t: ST.SType, h: {SEM.projection_where_check(s, pairs, w) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> SV.Where(s, SV.where_of(pairs, w)):
  match w:
    case None{}:
      Unit{}
    case Some{e}:
      where_sound(s, Some{SEM.rewrite_projected(e, pairs, True{})}, t, h)

def count_sound(m: Maybe<&2, A.CypherExpr>, +t: ST.SType, h: {SEM.count_expr_check(m) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> {SV.count_ok(m) == True{} : Bool}:
  %Equal.sym(R.CypherEval<ST.SType>, SEM.count_expr_check(m), R.eval_ok{t}, h) : {SV.is_ok(_) == True{} : Bool}
  {==}

# the tail of sproj_after, from its WHERE on
def pa_tail(+items: List<&2, A.CypherReturnItem>, +is_with: Bool, +post: Scope()) -> R.CypherEval<Scope()>:
  Bool.pick(R.CypherEval<Scope()>, Bool.and(is_with, SEM.items_unaliased(items)), R.eval_error{SEM.serr("NoExpressionAlias")}, Bool.pick(R.CypherEval<Scope()>, SEM.names_have_duplicate(SEM.item_explicit_names(items)), R.eval_error{SEM.serr("ColumnNameConflict")}, R.eval_ok{post}))

def pa_where(+vis: Scope(), +pairs: List<&2, SEM.SPair>, +w: Maybe<&2, A.CypherExpr>, +items: List<&2, A.CypherReturnItem>, +is_with: Bool, +post: Scope()) -> R.CypherEval<Scope()>:
  SEM.rbind(ST.SType, Scope(), SEM.projection_where_check(vis, pairs, w), t4 => pa_tail(items, is_with, post))

def pa_limit(+limit: Maybe<&2, A.CypherExpr>, +vis: Scope(), +pairs: List<&2, SEM.SPair>, +w: Maybe<&2, A.CypherExpr>, +items: List<&2, A.CypherReturnItem>, +is_with: Bool, +post: Scope()) -> R.CypherEval<Scope()>:
  SEM.rbind(ST.SType, Scope(), SEM.count_expr_check(limit), t3 => pa_where(vis, pairs, w, items, is_with, post))

def pa_skip(+skip: Maybe<&2, A.CypherExpr>, +limit: Maybe<&2, A.CypherExpr>, +vis: Scope(), +pairs: List<&2, SEM.SPair>, +w: Maybe<&2, A.CypherExpr>, +items: List<&2, A.CypherReturnItem>, +is_with: Bool, +post: Scope()) -> R.CypherEval<Scope()>:
  SEM.rbind(ST.SType, Scope(), SEM.count_expr_check(skip), t2 => pa_limit(limit, vis, pairs, w, items, is_with, post))

def after_sound(+s: Scope(), +items: List<&2, A.CypherReturnItem>, +distinct: Bool, +w: Maybe<&2, A.CypherExpr>, +order: List<&2, A.CypherSortItem>, +skip: Maybe<&2, A.CypherExpr>, +limit: Maybe<&2, A.CypherExpr>, +is_with: Bool, +post: Scope(), +out: Scope(), -P: Type,
  h: {SEM.sproj_after(s, items, distinct, w, order, skip, limit, is_with, SEM.items_have_aggregate(items), post) == R.eval_ok{out} : R.CypherEval<Scope()>},
  k: @h1: {SV.ambiguous(SEM.items_have_aggregate(items), items) == False{} : Bool}
    -> @e2: SV.Rule<SV.orders{SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), List.append(&2, String, SEM.grouping_keys(items), SEM.scope_names(post)), SEM.items_have_aggregate(items), SEM.order_exprs(order)}>
    -> @h2: {SV.count_ok(skip) == True{} : Bool}
    -> @h3: {SV.count_ok(limit) == True{} : Bool}
    -> @e3: SV.Where(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SV.where_of(SEM.item_pairs(items), w))
    -> @h4: {SV.unaliased(is_with, items) == False{} : Bool}
    -> @h5: {SV.duplicate_columns(items) == False{} : Bool}
    -> @ho: {post == out : Scope()}
    -> P
) -> P:
  pick_err_k(Scope(), SV.ambiguous(SEM.items_have_aggregate(items), items), SEM.serr("AmbiguousAggregationExpression"),
    SEM.rbind(ST.SType, Scope(), SEM.order_check(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), List.append(&2, String, SEM.grouping_keys(items), SEM.scope_names(post)), SEM.items_have_aggregate(items), SEM.order_exprs(order)), t1 => pa_skip(skip, limit, SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w, items, is_with, post)),
    out, P, h, h1 => hr1 =>
  rbind_k(ST.SType, Scope(), SEM.order_check(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), List.append(&2, String, SEM.grouping_keys(items), SEM.scope_names(post)), SEM.items_have_aggregate(items), SEM.order_exprs(order)), t1 => pa_skip(skip, limit, SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w, items, is_with, post), out, P, hr1, +t1 => ho => hr2 =>
  rbind_k(ST.SType, Scope(), SEM.count_expr_check(skip), t2 => pa_limit(limit, SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w, items, is_with, post), out, P, hr2, t2 => hk => hr3 =>
  rbind_k(ST.SType, Scope(), SEM.count_expr_check(limit), t3 => pa_where(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w, items, is_with, post), out, P, hr3, t3 => hl => hr4 =>
  rbind_k(ST.SType, Scope(), SEM.projection_where_check(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w), t4 => pa_tail(items, is_with, post), out, P, hr4, +t4 => hw => hr5 =>
  pick_err_k(Scope(), SV.unaliased(is_with, items), SEM.serr("NoExpressionAlias"), Bool.pick(R.CypherEval<Scope()>, SEM.names_have_duplicate(SEM.item_explicit_names(items)), R.eval_error{SEM.serr("ColumnNameConflict")}, R.eval_ok{post}), out, P, hr5, h4 => hr6 =>
  pick_err_k(Scope(), SV.duplicate_columns(items), SEM.serr("ColumnNameConflict"), R.eval_ok{post}, out, P, hr6, h5 => hr7 =>
    k(h1,
      orders_sound(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), List.append(&2, String, SEM.grouping_keys(items), SEM.scope_names(post)), SEM.items_have_aggregate(items), SEM.order_exprs(order), t1, ho),
      count_sound(skip, t2, hk), count_sound(limit, t3, hl),
      pwhere_sound(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w, t4, hw),
      h4, h5, ok_inj(Scope(), post, out, hr7)))))))))

def proj_sound(+s: Scope(), pr: A.CypherProjection, +is_with: Bool, +out: Scope(), h: {SEM.sproj(s, pr, is_with) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.projection{s, pr, is_with, out}>:
  match pr:
    case A.cypher_projection{+distinct, +items, +w, +order, +skip, +limit}:
      pick_err_k(Scope(), SV.star_of_nothing(is_with, items, s), SEM.serr("NoVariablesInScope"), SEM.rbind(Scope(), Scope(), SEM.items_svars(s, items), +projected => SEM.sproj_after(s, items, distinct, w, order, skip, limit, is_with, SEM.items_have_aggregate(items), SV.after(SEM.items_have_star(items), s, projected))), out, SV.Rule<SV.projection{s, A.cypher_projection{distinct, items, w, order, skip, limit}, is_with, out}>, h, h0 => h1 =>
        rbind_k(Scope(), Scope(), SEM.items_svars(s, items), +projected => SEM.sproj_after(s, items, distinct, w, order, skip, limit, is_with, SEM.items_have_aggregate(items), SV.after(SEM.items_have_star(items), s, projected)), out, SV.Rule<SV.projection{s, A.cypher_projection{distinct, items, w, order, skip, limit}, is_with, out}>, h1, +cols => hc => h2 =>
          after_sound(s, items, distinct, w, order, skip, limit, is_with, SV.after(SEM.items_have_star(items), s, cols), out, SV.Rule<SV.projection{s, A.cypher_projection{distinct, items, w, order, skip, limit}, is_with, out}>, h2, ha => e2 => hk => hl => e3 => hu => hd => ho =>
            out_eq(z => SV.projection{s, A.cypher_projection{distinct, items, w, order, skip, limit}, is_with, z}, SV.after(SEM.items_have_star(items), s, cols), out, ho,
              SV.Project{s, distinct, items, w, order, skip, limit, is_with, cols, h0, columns_sound(s, items, cols, hc), ha, e2, hk, hl, e3, hu, hd, {==}}))))

def args_sound(es: List<&2, A.CypherExpr>, types: List<&2, String>, +s: Scope(), +t: ST.SType, h: {SEM.call_args_check(es, types, s) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> SV.Rule<SV.args{s, es, types}>:
  match es:
    case Nil{}:
      SV.ArgsEnd{s, types, {==}}
    case +e <> +rest:
      match types:
        case Nil{}:
          SP.bind_k(SEM.sx_value(s, ST.sagg_forbidden{}, e), t1 => SEM.call_args_check(rest, Nil{}, s), t, SV.Rule<SV.args{s, e <> rest, Nil{}}>, h, +u => hu => hr =>
            SV.ArgUndeclared{s, e, rest, u, SL.check_sound(e, s, ST.sagg_forbidden{}, u, hu), args_sound(rest, Nil{}, s, t, hr), {==}})
        case +d <> +ds:
          SP.bind_k(SEM.sx_value(s, ST.sagg_forbidden{}, e), t1 => Bool.pick(R.CypherEval<ST.SType>, SEM.type_accepts(d, t1), SEM.call_args_check(rest, ds, s), R.eval_error{SEM.serr("InvalidArgumentType")}), t, SV.Rule<SV.args{s, e <> rest, d <> ds}>, h, +u => hu => hr =>
            pick_ok_k(ST.SType, SEM.type_accepts(d, u), SEM.call_args_check(rest, ds, s), SEM.serr("InvalidArgumentType"), t, SV.Rule<SV.args{s, e <> rest, d <> ds}>, hr, ha => hr2 =>
              SV.ArgDeclared{s, e, rest, d, ds, u, SL.check_sound(e, s, ST.sagg_forbidden{}, u, hu), ha, args_sound(rest, ds, s, t, hr2), {==}}))

def arguments_go(c: Bool, +params: List<&2, String>, +s: Scope(), +ins: List<&2, String>, +types: List<&2, String>, +es: List<&2, A.CypherExpr>, +t: ST.SType,
  hc: {SEM.args_implicit(es) == c : Bool},
  h: {Bool.pick(R.CypherEval<ST.SType>, c, Bool.pick(R.CypherEval<ST.SType>, SEM.names_missing(ins, params), R.eval_error{R.runtime_semantic_error{"ParameterMissing", "MissingParameter"}}, R.eval_ok{ST.st_any{}}), Bool.pick(R.CypherEval<ST.SType>, Nat.is_eq(List.length(&2, A.CypherExpr, es), List.length(&2, String, ins)), SEM.call_args_check(es, types, s), R.eval_error{SEM.serr("InvalidNumberOfArguments")})) == R.eval_ok{t} : R.CypherEval<ST.SType>}
) -> SV.Rule<SV.arguments{params, s, ins, types, es}>:
  match c:
    case True{}:
      pick_err_k(ST.SType, SEM.names_missing(ins, params), R.runtime_semantic_error{"ParameterMissing", "MissingParameter"}, R.eval_ok{ST.st_any{}}, t, SV.Rule<SV.arguments{params, s, ins, types, es}>, h, hn => hr =>
        SV.Implicit{params, s, ins, types, es, hc, hn, {==}})
    case False{}:
      pick_ok_k(ST.SType, Nat.is_eq(List.length(&2, A.CypherExpr, es), List.length(&2, String, ins)), SEM.call_args_check(es, types, s), SEM.serr("InvalidNumberOfArguments"), t, SV.Rule<SV.arguments{params, s, ins, types, es}>, h, hl => hr =>
        SV.Explicit{params, s, ins, types, es, hc, hl, args_sound(es, types, s, t, hr), {==}})

def arguments_sound(+params: List<&2, String>, +s: Scope(), +ins: List<&2, String>, +types: List<&2, String>, +es: List<&2, A.CypherExpr>, +t: ST.SType, h: {SEM.call_arguments_check(params, s, ins, types, es) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> SV.Rule<SV.arguments{params, s, ins, types, es}>:
  arguments_go(SEM.args_implicit(es), params, s, ins, types, es, t, {==}, h)

def found_sound(found: Maybe<&2, PE.CypherProcedure>, -n: Nat, +params: List<&2, String>, +procs: List<&2, PE.CypherProcedure>, +standalone: Bool, +s: Scope(), +ns: Maybe<&2, String>, +name: String, +es: List<&2, A.CypherExpr>, +yields: List<&2, A.CypherYieldItem>, +w: Maybe<&2, A.CypherExpr>, +out: Scope(),
  hf: {PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs) == found : Maybe<&2, PE.CypherProcedure>},
  hm: {Bool.or(standalone, Bool.not(SV.implicit(es))) == True{} : Bool},
  hy: {Bool.or(standalone, Bool.not(SV.yields_all(yields))) == True{} : Bool},
  h: {SEM.sc_call_found(standalone, found, params, s, es, yields, w) == R.eval_ok{out} : R.CypherEval<Scope()>}
) -> SV.Rule<SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, out}>:
  match found:
    case None{}:
      no_err(Scope(), SV.Rule<SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, out}>, R.runtime_semantic_error{"ProcedureError", "ProcedureNotFound"}, out, h)
    case Some{+p}:
      pick_err_k(Scope(), Bool.and(Bool.and(Bool.not(standalone), SEM.yields_none(yields)), Bool.not(SEM.yields_none_outputs(SV.outputs(p)))), SEM.serr("UndefinedVariable"),
        Bool.pick(R.CypherEval<Scope()>, SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}),
        out, SV.Rule<SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, out}>, h, ho => h0 =>
      pick_ok_k(Scope(), SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), SEM.serr("UnknownProcedureOutput"), out, SV.Rule<SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, out}>, h0, hk => h1 =>
      rbind_k(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w), out, SV.Rule<SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, out}>, h1, +t => ha => h2 =>
      pick_err_k(Scope(), SV.rebinds(SV.yielded(yields, p), s), SEM.serr("VariableAlreadyBound"), SEM.after_type(SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), SEM.names_svars(SV.yielded(yields, p), s)), out, SV.Rule<SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, out}>, h2, hb => h3 =>
      after_k(SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), SEM.names_svars(SV.yielded(yields, p), s), out, SV.Rule<SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, out}>, h3, +t2 => hw => +hs =>
        out_eq(z => SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, z}, SEM.names_svars(SV.yielded(yields, p), s), out, hs,
          SV.CallProc{n, params, procs, standalone, s, ns, name, es, yields, w, p, hm, hy, hf, ho, hk, arguments_sound(params, s, SV.inputs(p), SV.input_types(p), es, t, ha), hb, where_sound(SEM.names_svars(SV.yielded(yields, p), s), w, t2, hw), {==}}))))))

def call_sound(-n: Nat, ctx: SEM.SCtx, +s: Scope(), call: A.CypherProcedureCall, +out: Scope(), h: {SEM.sc_call(ctx, s, call) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{n, ctx, s, A.clause_reading{A.clause_call{call}}, out}>:
  match ctx:
    case SEM.sctx{+params, +procs, +standalone}:
      match call:
        case A.cypher_procedure_call{+ns, +name, +es, +yields, +w}:
          pick_ok_k(Scope(), Bool.or(standalone, Bool.not(SV.implicit(es))), Bool.pick(R.CypherEval<Scope()>, Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}), SEM.serr("InvalidArgumentPassingMode"), out, SV.Rule<SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, out}>, h, hm => h1 =>
            pick_ok_k(Scope(), Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), SEM.serr("UnexpectedSyntax"), out, SV.Rule<SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, out}>, h1, hy => h2 =>
              found_sound(PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), n, params, procs, standalone, s, ns, name, es, yields, w, out, {==}, hm, hy, h2)))

# --- Clauses -----------------------------------------------------------------------------------------

def Hook() -> Type:
  SEM.SCtx -> Scope() -> List<&2, T.CypherToken> -> R.CypherEval<Scope()>

# what the hook accepts is a subquery valid n deep
def HookSound(hook: Hook(), -n: Nat) -> Type:
  @ctx: SEM.SCtx -> @s: Scope() -> @+tokens: List<&2, T.CypherToken> -> @out: Scope() -> @h: {hook(ctx, s, tokens) == R.eval_ok{out} : R.CypherEval<Scope()>} -> SV.Rule<SV.clause{n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>

def match_k(+s: Scope(), +p: A.CypherPattern, +w: Maybe<&2, A.CypherExpr>, +out: Scope(), -P: Type, h: {SEM.sc_match(s, p, w) == R.eval_ok{out} : R.CypherEval<Scope()>}, k: @t: ST.SType -> @e1: S.HasType(s, ST.sagg_forbidden{}, A.expr_exists{p}, t) -> @e2: SV.Rule<SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}> -> @e3: SV.Where(out, w) -> P) -> P:
  rbind_k(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), out, P, h, +u => hu => hf =>
    after_k(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s, u, P, hu, +t => ht => +hs =>
      rbind_k(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, P, at_k(Scope(), Scope(), z => SEM.sc_match_bound(z, p, w), u, s, out, Equal.sym(Scope(), s, u, hs), hf), +v => hv => hw =>
        after_k(SEM.where_check(v, w), v, out, P, hw, +t2 => hwt => +hvo =>
          k(t, SL.check_sound(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, ht),
            out_eq(z => SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, z}, v, out, hvo, binds_sound(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}, v, hv)),
            where_sound(out, w, t2, at_k(Scope(), ST.SType, z => SEM.where_check(z, w), v, out, t2, hvo, hwt)))))))

def clause_sound(~hook: Hook(), -n: Nat, hs: HookSound(hook, n), +ctx: SEM.SCtx, +s: Scope(), c: A.CypherQueryClause, +out: Scope(), h: {SEM.sq_clause(~hook, ctx, s, c) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{n, ctx, s, c, out}>:
  match c:
    case A.clause_reading{A.clause_match{o, +p, +w}}:
      match_k(s, p, w, out, SV.Rule<SV.clause{n, ctx, s, A.clause_reading{A.clause_match{o, p, w}}, out}>, h, t => e1 => e2 => e3 =>
        SV.Match{n, ctx, s, o, p, w, t, out, e1, e2, e3, {==}})
    case A.clause_reading{A.clause_mandatory_match{+p, +w}}:
      match_k(s, p, w, out, SV.Rule<SV.clause{n, ctx, s, A.clause_reading{A.clause_mandatory_match{p, w}}, out}>, h, t => e1 => e2 => e3 =>
        SV.MandatoryMatch{n, ctx, s, p, w, t, out, e1, e2, e3, {==}})
    case A.clause_reading{A.clause_unwind{+e, +x}}:
      rbind_k(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, e), t => Bool.pick(R.CypherEval<Scope()>, SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t)} <> s}), out, SV.Rule<SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, out}>, h, +t => ht => hp =>
        pick_err_k(Scope(), SEM.scope_has(x, s), SEM.serr("VariableAlreadyBound"), R.eval_ok{ST.svar{x, ST.st_elem(t)} <> s}, out, SV.Rule<SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, out}>, hp, hn => ho =>
          out_eq(z => SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, z}, ST.svar{x, ST.st_elem(t)} <> s, out, ok_inj(Scope(), ST.svar{x, ST.st_elem(t)} <> s, out, ho),
            SV.Unwind{n, ctx, s, e, x, t, SL.check_sound(e, s, ST.sagg_forbidden{}, t, ht), has_none(x, s, hn), {==}})))
    case A.clause_reading{A.clause_with{+pr}}:
      SV.With{n, ctx, s, pr, out, proj_sound(s, pr, True{}, out, h), {==}}
    case A.clause_reading{A.clause_call{call}}:
      call_sound(n, ctx, s, call, out, h)
    case A.clause_reading{A.clause_subquery{tokens}}:
      hs(ctx, s, tokens, out, h)
    case A.clause_updating{+u}:
      SV.Updating{n, ctx, s, u, out, updates_sound([u], s, out, h), {==}}

# --- Completeness: composing accepted parts ----------------------------------------------------

def rbind_c(X: Data, Y: Data, -r: R.CypherEval<X>, -f: X -> R.CypherEval<Y>, -u: X, -out: Y, hr: {r == R.eval_ok{u} : R.CypherEval<X>}, hf: {f(u) == R.eval_ok{out} : R.CypherEval<Y>}) -> {SEM.rbind(X, Y, r, f) == R.eval_ok{out} : R.CypherEval<Y>}:
  %Equal.sym(R.CypherEval<X>, r, R.eval_ok{u}, hr) : {SEM.rbind(X, Y, _, f) == R.eval_ok{out} : R.CypherEval<Y>}
  hf

def sbind_c(-r: R.CypherEval<ST.SType>, -f: ST.SType -> R.CypherEval<ST.SType>, -u: ST.SType, -out: ST.SType, hr: {r == R.eval_ok{u} : R.CypherEval<ST.SType>}, hf: {f(u) == R.eval_ok{out} : R.CypherEval<ST.SType>}) -> {SEM.sbind(r, f) == R.eval_ok{out} : R.CypherEval<ST.SType>}:
  %Equal.sym(R.CypherEval<ST.SType>, r, R.eval_ok{u}, hr) : {SEM.sbind(_, f) == R.eval_ok{out} : R.CypherEval<ST.SType>}
  hf

def pick_c(X: Data, -c: Bool, -a: R.CypherEval<X>, -b: R.CypherEval<X>, -out: X, hc: {c == True{} : Bool}, ha: {a == R.eval_ok{out} : R.CypherEval<X>}) -> {Bool.pick(R.CypherEval<X>, c, a, b) == R.eval_ok{out} : R.CypherEval<X>}:
  %Equal.sym(Bool, c, True{}, hc) : {Bool.pick(R.CypherEval<X>, _, a, b) == R.eval_ok{out} : R.CypherEval<X>}
  ha

def pick_cf(X: Data, -c: Bool, -a: R.CypherEval<X>, -b: R.CypherEval<X>, -out: X, hc: {c == False{} : Bool}, hb: {b == R.eval_ok{out} : R.CypherEval<X>}) -> {Bool.pick(R.CypherEval<X>, c, a, b) == R.eval_ok{out} : R.CypherEval<X>}:
  %Equal.sym(Bool, c, False{}, hc) : {Bool.pick(R.CypherEval<X>, _, a, b) == R.eval_ok{out} : R.CypherEval<X>}
  hb

# f at b is ok, a is b: f at a is
def at_c(A: Data, X: Data, -f: A -> R.CypherEval<X>, -a: A, -b: A, -out: X, ha: {a == b : A}, h: {f(b) == R.eval_ok{out} : R.CypherEval<X>}) -> {f(a) == R.eval_ok{out} : R.CypherEval<X>}:
  %Equal.sym(A, a, b, ha) : {f(_) == R.eval_ok{out} : R.CypherEval<X>}
  h

def count_k(r: R.CypherEval<ST.SType>, -P: Type, h: {SV.is_ok(r) == True{} : Bool}, k: @t: ST.SType -> @hr: {r == R.eval_ok{t} : R.CypherEval<ST.SType>} -> P) -> P:
  match r:
    case R.eval_ok{t}:
      k(t, {==})
    case R.eval_error{e}:
      ft(P, h)

def pwhere_complete(+s: Scope(), +pairs: List<&2, SEM.SPair>, w: Maybe<&2, A.CypherExpr>, d: SV.Where(s, SV.where_of(pairs, w))) -> {SEM.projection_where_check(s, pairs, w) == R.eval_ok{ST.st_bool{}} : R.CypherEval<ST.SType>}:
  match w:
    case None{}:
      {==}
    case Some{e}:
      where_complete(s, Some{SEM.rewrite_projected(e, pairs, True{})}, d)

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def succ_inj(-m: Nat, -k: Nat, h: {1n+m == 1n+k : Nat}) -> {m == k : Nat}:
  Equal.cong(Nat, Nat, pred, 1n+m, 1n+k, h)

def is_succ(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+m:
      Unit

def succ_zero(-P: Type, -m: Nat, h: {1n+m == 0n : Nat}) -> P:
  Empty.absurd(P, (%h : is_succ(_); Unit{}))

def Cols() -> Data:
  Maybe<&2, List<&2, String>>

def create_c(+s: Scope(), +d: Bool, +p: A.CypherPattern, +out: Scope(), t: ST.SType, hb: {SEM.bind_go(SEM.pattern_binds(p), SEM.smode_create{}, s, Nil{}) == R.eval_ok{out} : R.CypherEval<Scope()>}, hc: {SV.creatable(d, SEM.pattern_rels(p)) == True{} : Bool}, e2: S.HasType(out, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}, t)) -> {SEM.sc_create(s, d, p) == R.eval_ok{out} : R.CypherEval<Scope()>}:
  rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_create{}, s, Nil{}), +next => SEM.rbind(Bool, Scope(), SEM.check_update_rels(d, SEM.pattern_rels(p)), ok => SEM.after_type(SEM.sx_value(next, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}), next)), out, out, hb,
    rbind_c(Bool, Scope(), SEM.check_update_rels(d, SEM.pattern_rels(p)), ok => SEM.after_type(SEM.sx_value(out, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}), out), True{}, out, creat_complete(SEM.pattern_rels(p), d, hc),
      rbind_c(ST.SType, Scope(), SEM.sx_value(out, ST.sagg_forbidden{}, A.expr_list{SEM.pattern_exprs(p)}), t2 => R.eval_ok{out}, t, out, SL.check_complete(A.expr_list{SEM.pattern_exprs(p)}, out, ST.sagg_forbidden{}, t, e2), {==})))

def after_complete(+s: Scope(), +items: List<&2, A.CypherReturnItem>, +distinct: Bool, +w: Maybe<&2, A.CypherExpr>, +order: List<&2, A.CypherSortItem>, +skip: Maybe<&2, A.CypherExpr>, +limit: Maybe<&2, A.CypherExpr>, +is_with: Bool, +post: Scope(),
  h1: {SV.ambiguous(SEM.items_have_aggregate(items), items) == False{} : Bool},
  ho: {SEM.order_check(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), List.append(&2, String, SEM.grouping_keys(items), SEM.scope_names(post)), SEM.items_have_aggregate(items), SEM.order_exprs(order)) == R.eval_ok{ST.st_any{}} : R.CypherEval<ST.SType>},
  h2: {SV.count_ok(skip) == True{} : Bool},
  h3: {SV.count_ok(limit) == True{} : Bool},
  e3: SV.Where(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SV.where_of(SEM.item_pairs(items), w)),
  h4: {SV.unaliased(is_with, items) == False{} : Bool},
  h5: {SV.duplicate_columns(items) == False{} : Bool}
) -> {SEM.sproj_after(s, items, distinct, w, order, skip, limit, is_with, SEM.items_have_aggregate(items), post) == R.eval_ok{post} : R.CypherEval<Scope()>}:
  count_k(SEM.count_expr_check(skip), {SEM.sproj_after(s, items, distinct, w, order, skip, limit, is_with, SEM.items_have_aggregate(items), post) == R.eval_ok{post} : R.CypherEval<Scope()>}, h2, t2 => hk =>
    count_k(SEM.count_expr_check(limit), {SEM.sproj_after(s, items, distinct, w, order, skip, limit, is_with, SEM.items_have_aggregate(items), post) == R.eval_ok{post} : R.CypherEval<Scope()>}, h3, t3 => hl =>
      pick_cf(Scope(), SV.ambiguous(SEM.items_have_aggregate(items), items), R.eval_error{SEM.serr("AmbiguousAggregationExpression")},
        SEM.rbind(ST.SType, Scope(), SEM.order_check(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), List.append(&2, String, SEM.grouping_keys(items), SEM.scope_names(post)), SEM.items_have_aggregate(items), SEM.order_exprs(order)), t1 => pa_skip(skip, limit, SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w, items, is_with, post)),
        post, h1,
      rbind_c(ST.SType, Scope(), SEM.order_check(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), List.append(&2, String, SEM.grouping_keys(items), SEM.scope_names(post)), SEM.items_have_aggregate(items), SEM.order_exprs(order)), t1 => pa_skip(skip, limit, SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w, items, is_with, post), ST.st_any{}, post, ho,
      rbind_c(ST.SType, Scope(), SEM.count_expr_check(skip), t2 => pa_limit(limit, SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w, items, is_with, post), t2, post, hk,
      rbind_c(ST.SType, Scope(), SEM.count_expr_check(limit), t3 => pa_where(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w, items, is_with, post), t3, post, hl,
      rbind_c(ST.SType, Scope(), SEM.projection_where_check(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w), t4 => pa_tail(items, is_with, post), ST.st_bool{}, post, pwhere_complete(SV.visible(SEM.items_have_aggregate(items), distinct, post, s), SEM.item_pairs(items), w, e3),
      pick_cf(Scope(), SV.unaliased(is_with, items), R.eval_error{SEM.serr("NoExpressionAlias")}, Bool.pick(R.CypherEval<Scope()>, SEM.names_have_duplicate(SEM.item_explicit_names(items)), R.eval_error{SEM.serr("ColumnNameConflict")}, R.eval_ok{post}), post, h4,
      pick_cf(Scope(), SV.duplicate_columns(items), R.eval_error{SEM.serr("ColumnNameConflict")}, R.eval_ok{post}, post, h5, {==})))))))))

# --- Generated by tools/spec_valid_proof_gen.py from here on (do not edit below) ---

# --- Completeness, without subqueries ------------------------------------------------------------
# what a derivation says the check answers

def Met1(j: SV.Judgment) -> Type:
  match j:
    case SV.binds{s, m, items, l, out}:
      {SEM.bind_go(items, m, s, l) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.deletes{s, es}:
      {SEM.delete_check(s, es) == R.eval_ok{ST.st_any{}} : R.CypherEval<ST.SType>}
    case SV.columns{s, items, cols}:
      {SEM.items_svars(s, items) == R.eval_ok{cols} : R.CypherEval<Scope()>}
    case SV.orders{s, pairs, keys, g, es}:
      {SEM.order_check(s, pairs, keys, g, es) == R.eval_ok{ST.st_any{}} : R.CypherEval<ST.SType>}
    case SV.projection{s, pr, w, out}:
      {SEM.sproj(s, pr, w) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.args{s, es, types}:
      {SEM.call_args_check(es, types, s) == R.eval_ok{ST.st_any{}} : R.CypherEval<ST.SType>}
    case SV.arguments{params, s, ins, types, es}:
      {SEM.call_arguments_check(params, s, ins, types, es) == R.eval_ok{ST.st_any{}} : R.CypherEval<ST.SType>}
    # an update, then the updates after it
    case SV.update{s, u, out}:
      @rest: List<&2, A.CypherUpdatingClause> -> @out2: Scope() -> @hr: {SEM.su_updates(rest, out) == R.eval_ok{out2} : R.CypherEval<Scope()>} -> {SEM.su_updates(u <> rest, s) == R.eval_ok{out2} : R.CypherEval<Scope()>}
    case SV.updates{s, us, out}:
      {SEM.su_updates(us, s) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case _:
      Unit
def complete1(-j: SV.Judgment, d: SV.Rule<j>) -> Met1(j):
  match d:
    case SV.BindEnd{s, m, l, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, Nil{}, l, s}, of) : Met1(_)
      {==}
    case SV.NodeNew{+s, m, +x, +d, +one, +rest, +l, +out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met1(_)
      rbind_c(Scope(), Scope(), SEM.bind_node(ST.scope_get(x, s), m, x, d, one, s), next => SEM.bind_go(rest, m, next, l), ST.svar{x, ST.st_node{}} <> s, out, at_c(Maybe<&2, ST.SType>, Scope(), z => SEM.bind_node(z, m, x, d, one, s), ST.scope_get(x, s), None{}, ST.svar{x, ST.st_node{}} <> s, h, {==}), complete1(SV.binds{ST.svar{x, ST.st_node{}} <> s, m, rest, l, out}, e))
    case SV.NodeMatched{+s, +x, +d, +one, +t, +rest, +l, +out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met1(_)
      rbind_c(Scope(), Scope(), SEM.bind_node(ST.scope_get(x, s), SEM.smode_match{}, x, d, one, s), next => SEM.bind_go(rest, SEM.smode_match{}, next, l), s, out, at_c(Maybe<&2, ST.SType>, Scope(), z => SEM.bind_node(z, SEM.smode_match{}, x, d, one, s), ST.scope_get(x, s), Some{t}, s, h, pick_c(Scope(), ST.holds_node(t), R.eval_ok{s}, R.eval_error{SEM.serr("VariableTypeConflict")}, s, hk, {==})), complete1(SV.binds{s, SEM.smode_match{}, rest, l, out}, e))
    case SV.NodeLinked{+s, +x, +d, +one, +t, +rest, +l, +out, h, hd, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met1(_)
      rbind_c(Scope(), Scope(), SEM.bind_node(ST.scope_get(x, s), SEM.smode_create{}, x, d, one, s), next => SEM.bind_go(rest, SEM.smode_create{}, next, l), s, out, at_c(Maybe<&2, ST.SType>, Scope(), z => SEM.bind_node(z, SEM.smode_create{}, x, d, one, s), ST.scope_get(x, s), Some{t}, s, h, pick_cf(Scope(), Bool.or(d, one), R.eval_error{SEM.serr("VariableAlreadyBound")}, SEM.bind_existing(ST.holds_node(t), s), s, hd, pick_c(Scope(), ST.holds_node(t), R.eval_ok{s}, R.eval_error{SEM.serr("VariableTypeConflict")}, s, hk, {==}))), complete1(SV.binds{s, SEM.smode_create{}, rest, l, out}, e))
    case SV.RelNew{+s, m, +x, +v, +rest, +l, +out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_rel{x, v} <> rest, l, out}, of) : Met1(_)
      rbind_c(Scope(), Scope(), SEM.bind_rel(ST.scope_get(x, s), m, x, v, List.contains(~String, ~String.eq, l, x), s), next => SEM.bind_go(rest, m, next, x <> l), ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, out, at_c(Maybe<&2, ST.SType>, Scope(), z => SEM.bind_rel(z, m, x, v, List.contains(~String, ~String.eq, l, x), s), ST.scope_get(x, s), None{}, ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, h, {==}), complete1(SV.binds{ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, m, rest, x <> l, out}, e))
    case SV.RelMatched{+s, +x, +t, +rest, +l, +out, h, hl, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out}, of) : Met1(_)
      rbind_c(Scope(), Scope(), SEM.bind_rel(ST.scope_get(x, s), SEM.smode_match{}, x, False{}, List.contains(~String, ~String.eq, l, x), s), next => SEM.bind_go(rest, SEM.smode_match{}, next, x <> l), s, out, at_c(Maybe<&2, ST.SType>, Scope(), z => SEM.bind_rel(z, SEM.smode_match{}, x, False{}, List.contains(~String, ~String.eq, l, x), s), ST.scope_get(x, s), Some{t}, s, h, pick_cf(Scope(), List.contains(~String, ~String.eq, l, x), R.eval_error{SEM.serr("RelationshipUniquenessViolation")}, SEM.bind_existing(ST.holds_rel(t), s), s, hl, pick_c(Scope(), ST.holds_rel(t), R.eval_ok{s}, R.eval_error{SEM.serr("VariableTypeConflict")}, s, hk, {==}))), complete1(SV.binds{s, SEM.smode_match{}, rest, x <> l, out}, e))
    case SV.RelsMatched{+s, +x, +t, +rest, +l, +out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, True{}} <> rest, l, out}, of) : Met1(_)
      rbind_c(Scope(), Scope(), SEM.bind_rel(ST.scope_get(x, s), SEM.smode_match{}, x, True{}, List.contains(~String, ~String.eq, l, x), s), next => SEM.bind_go(rest, SEM.smode_match{}, next, x <> l), s, out, at_c(Maybe<&2, ST.SType>, Scope(), z => SEM.bind_rel(z, SEM.smode_match{}, x, True{}, List.contains(~String, ~String.eq, l, x), s), ST.scope_get(x, s), Some{t}, s, h, pick_c(Scope(), ST.holds_rels(t), R.eval_ok{s}, R.eval_error{SEM.serr("VariableTypeConflict")}, s, hk, {==})), complete1(SV.binds{s, SEM.smode_match{}, rest, x <> l, out}, e))
    case SV.PathNew{+s, m, +x, +rest, +l, +out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_path{x} <> rest, l, out}, of) : Met1(_)
      rbind_c(Scope(), Scope(), SEM.bind_path(x, ST.scope_get(x, s), s), next => SEM.bind_go(rest, m, next, l), ST.svar{x, ST.st_path{}} <> s, out, at_c(Maybe<&2, ST.SType>, Scope(), z => SEM.bind_path(x, z, s), ST.scope_get(x, s), None{}, ST.svar{x, ST.st_path{}} <> s, h, {==}), complete1(SV.binds{ST.svar{x, ST.st_path{}} <> s, m, rest, l, out}, e))
    case SV.DeleteEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, Nil{}}, of) : Met1(_)
      {==}
    case SV.DeleteOne{+s, +e, +es, +t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, e <> es}, of) : Met1(_)
      sbind_c(SEM.sx_value(s, ST.sagg_forbidden{}, e), t1 => SEM.sbind(SEM.delete_type(t1), t2 => SEM.delete_check(s, es)), t, ST.st_any{}, SL.check_complete(e, s, ST.sagg_forbidden{}, t, e1), sbind_c(SEM.delete_type(t), t2 => SEM.delete_check(s, es), t, ST.st_any{}, pick_c(ST.SType, ST.deletable(t), R.eval_ok{t}, R.eval_error{SEM.serr("InvalidArgumentType")}, t, h, {==}), complete1(SV.deletes{s, es}, e2)))
    case SV.ColumnsEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, Nil{}, Nil{}}, of) : Met1(_)
      {==}
    case SV.ColumnStar{+s, +item, +rest, +cols, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, cols}, of) : Met1(_)
      rbind_c(Scope(), Scope(), SEM.item_svar(SEM.item_is_star(item), s, item), head => SEM.rbind(Scope(), Scope(), SEM.items_svars(s, rest), more => R.eval_ok{List.append(&2, ST.SVar, head, more)}), Nil{}, cols, at_c(Bool, Scope(), z => SEM.item_svar(z, s, item), SEM.item_is_star(item), True{}, Nil{}, h, {==}), rbind_c(Scope(), Scope(), SEM.items_svars(s, rest), more => R.eval_ok{List.append(&2, ST.SVar, Nil{}, more)}, cols, cols, complete1(SV.columns{s, rest, cols}, e), {==}))
    case SV.ColumnOf{+s, +item, +rest, +t, +cols, h, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, ST.svar{SEM.item_column(item), t} <> cols}, of) : Met1(_)
      rbind_c(Scope(), Scope(), SEM.item_svar(SEM.item_is_star(item), s, item), head => SEM.rbind(Scope(), Scope(), SEM.items_svars(s, rest), more => R.eval_ok{List.append(&2, ST.SVar, head, more)}), [ST.svar{SEM.item_column(item), t}], ST.svar{SEM.item_column(item), t} <> cols, at_c(Bool, Scope(), z => SEM.item_svar(z, s, item), SEM.item_is_star(item), False{}, [ST.svar{SEM.item_column(item), t}], h, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_allowed{}, SEM.item_expr(item)), t2 => R.eval_ok{[ST.svar{SEM.item_column(item), t2}]}, t, [ST.svar{SEM.item_column(item), t}], SL.check_complete(SEM.item_expr(item), s, ST.sagg_allowed{}, t, e1), {==})), rbind_c(Scope(), Scope(), SEM.items_svars(s, rest), more => R.eval_ok{List.append(&2, ST.SVar, [ST.svar{SEM.item_column(item), t}], more)}, cols, ST.svar{SEM.item_column(item), t} <> cols, complete1(SV.columns{s, rest, cols}, e2), {==}))
    case SV.OrdersEnd{s, pairs, keys, g, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, Nil{}}, of) : Met1(_)
      {==}
    case SV.OrderOne{+s, +pairs, +keys, +g, +e, +es, +t, h1, e1, h2, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, e <> es}, of) : Met1(_)
      pick_cf(ST.SType, Bool.and(Bool.not(g), SEM.expr_has_aggregate(e)), R.eval_error{SEM.serr("InvalidAggregation")}, SEM.sbind(SEM.sx_value(s, SV.agg_flag(g), SEM.rewrite_projected(e, pairs, True{})), t1 => Bool.pick(R.CypherEval<ST.SType>, Bool.or(Bool.not(g), SEM.grouping_ok(keys, e)), SEM.order_check(s, pairs, keys, g, es), R.eval_error{SEM.serr("AmbiguousAggregationExpression")})), ST.st_any{}, h1, sbind_c(SEM.sx_value(s, SV.agg_flag(g), SEM.rewrite_projected(e, pairs, True{})), t1 => Bool.pick(R.CypherEval<ST.SType>, Bool.or(Bool.not(g), SEM.grouping_ok(keys, e)), SEM.order_check(s, pairs, keys, g, es), R.eval_error{SEM.serr("AmbiguousAggregationExpression")}), t, ST.st_any{}, SL.check_complete(SEM.rewrite_projected(e, pairs, True{}), s, SV.agg_flag(g), t, e1), pick_c(ST.SType, Bool.or(Bool.not(g), SEM.grouping_ok(keys, e)), SEM.order_check(s, pairs, keys, g, es), R.eval_error{SEM.serr("AmbiguousAggregationExpression")}, ST.st_any{}, h2, complete1(SV.orders{s, pairs, keys, g, es}, e2))))
    case SV.Project{+s, +distinct, +items, +where_expr, +order, +skip, +limit, +is_with, +cols, h0, e1, h1, e2, h2, h3, e3, h4, h5, of}:
      %Equal.sym(SV.Judgment, j, SV.projection{s, A.cypher_projection{distinct, items, where_expr, order, skip, limit}, is_with, SV.after(SEM.items_have_star(items), s, cols)}, of) : Met1(_)
      pick_cf(Scope(), SV.star_of_nothing(is_with, items, s), R.eval_error{SEM.serr("NoVariablesInScope")}, SEM.rbind(Scope(), Scope(), SEM.items_svars(s, items), +projected => SEM.sproj_after(s, items, distinct, where_expr, order, skip, limit, is_with, SEM.items_have_aggregate(items), SV.after(SEM.items_have_star(items), s, projected))), SV.after(SEM.items_have_star(items), s, cols), h0, rbind_c(Scope(), Scope(), SEM.items_svars(s, items), +projected => SEM.sproj_after(s, items, distinct, where_expr, order, skip, limit, is_with, SEM.items_have_aggregate(items), SV.after(SEM.items_have_star(items), s, projected)), cols, SV.after(SEM.items_have_star(items), s, cols), complete1(SV.columns{s, items, cols}, e1), after_complete(s, items, distinct, where_expr, order, skip, limit, is_with, SV.after(SEM.items_have_star(items), s, cols), h1, complete1(SV.orders{SV.visible(SEM.items_have_aggregate(items), distinct, SV.after(SEM.items_have_star(items), s, cols), s), SEM.item_pairs(items), List.append(&2, String, SEM.grouping_keys(items), SEM.scope_names(SV.after(SEM.items_have_star(items), s, cols))), SEM.items_have_aggregate(items), SEM.order_exprs(order)}, e2), h2, h3, e3, h4, h5)))
    case SV.ArgsEnd{s, types, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, Nil{}, types}, of) : Met1(_)
      {==}
    case SV.ArgUndeclared{+s, +e, +es, +t, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, Nil{}}, of) : Met1(_)
      sbind_c(SEM.sx_value(s, ST.sagg_forbidden{}, e), t1 => SEM.call_args_check(es, Nil{}, s), t, ST.st_any{}, SL.check_complete(e, s, ST.sagg_forbidden{}, t, e1), complete1(SV.args{s, es, Nil{}}, e2))
    case SV.ArgDeclared{+s, +e, +es, +d, +ds, +t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, d <> ds}, of) : Met1(_)
      sbind_c(SEM.sx_value(s, ST.sagg_forbidden{}, e), t1 => Bool.pick(R.CypherEval<ST.SType>, SEM.type_accepts(d, t1), SEM.call_args_check(es, ds, s), R.eval_error{SEM.serr("InvalidArgumentType")}), t, ST.st_any{}, SL.check_complete(e, s, ST.sagg_forbidden{}, t, e1), pick_c(ST.SType, SEM.type_accepts(d, t), SEM.call_args_check(es, ds, s), R.eval_error{SEM.serr("InvalidArgumentType")}, ST.st_any{}, h, complete1(SV.args{s, es, ds}, e2)))
    case SV.Implicit{+params, s, +ins, types, +es, hi, h, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met1(_)
      at_c(Bool, ST.SType, z => Bool.pick(R.CypherEval<ST.SType>, z, Bool.pick(R.CypherEval<ST.SType>, SEM.names_missing(ins, params), R.eval_error{R.runtime_semantic_error{"ParameterMissing", "MissingParameter"}}, R.eval_ok{ST.st_any{}}), Bool.pick(R.CypherEval<ST.SType>, Nat.is_eq(List.length(&2, A.CypherExpr, es), List.length(&2, String, ins)), SEM.call_args_check(es, types, s), R.eval_error{SEM.serr("InvalidNumberOfArguments")})), SEM.args_implicit(es), True{}, ST.st_any{}, hi, pick_cf(ST.SType, SEM.names_missing(ins, params), R.eval_error{R.runtime_semantic_error{"ParameterMissing", "MissingParameter"}}, R.eval_ok{ST.st_any{}}, ST.st_any{}, h, {==}))
    case SV.Explicit{params, +s, +ins, +types, +es, hi, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met1(_)
      at_c(Bool, ST.SType, z => Bool.pick(R.CypherEval<ST.SType>, z, Bool.pick(R.CypherEval<ST.SType>, SEM.names_missing(ins, params), R.eval_error{R.runtime_semantic_error{"ParameterMissing", "MissingParameter"}}, R.eval_ok{ST.st_any{}}), Bool.pick(R.CypherEval<ST.SType>, Nat.is_eq(List.length(&2, A.CypherExpr, es), List.length(&2, String, ins)), SEM.call_args_check(es, types, s), R.eval_error{SEM.serr("InvalidNumberOfArguments")})), SEM.args_implicit(es), False{}, ST.st_any{}, hi, pick_c(ST.SType, Nat.is_eq(List.length(&2, A.CypherExpr, es), List.length(&2, String, ins)), SEM.call_args_check(es, types, s), R.eval_error{SEM.serr("InvalidNumberOfArguments")}, ST.st_any{}, h, complete1(SV.args{s, es, types}, e)))
    case SV.Match{n, ctx, s, optional, p, w, t, out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_match{optional, p, w}}, out}, of) : Met1(_)
      Unit{}
    case SV.MandatoryMatch{n, ctx, s, p, w, t, out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_mandatory_match{p, w}}, out}, of) : Met1(_)
      Unit{}
    case SV.Unwind{n, ctx, s, e, x, t, e1, h, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, ST.svar{x, ST.st_elem(t)} <> s}, of) : Met1(_)
      Unit{}
    case SV.With{n, ctx, s, pr, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_with{pr}}, out}, of) : Met1(_)
      Unit{}
    case SV.CallProc{n, params, procs, standalone, s, ns, name, es, yields, w, p, hm, hy, hf, ho, hk, e1, hb, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, SEM.names_svars(SV.yielded(yields, p), s)}, of) : Met1(_)
      Unit{}
    case SV.Subquery{m, ctx, s, tokens, q, out, hp, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{1n+m, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}, of) : Met1(_)
      Unit{}
    case SV.Create{+s, +p, +out, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_create{p}, out}, of) : Met1(_)
      rest => out2 => hr => rbind_c(Scope(), Scope(), SEM.su_one(s, A.clause_create{p}), next => SEM.su_updates(rest, next), out, out2, create_c(s, True{}, p, out, t, complete1(SV.binds{s, SEM.smode_create{}, SEM.pattern_binds(p), Nil{}, out}, e1), h, e2), hr)
    case SV.Merge{+s, +p, +actions, +out, t, +u, e1, h, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_merge{p, actions}, out}, of) : Met1(_)
      rest => out2 => hr => rbind_c(Scope(), Scope(), SEM.su_one(s, A.clause_merge{p, actions}), next => SEM.su_updates(rest, next), out, out2, rbind_c(Scope(), Scope(), SEM.sc_create(s, False{}, p), +next => SEM.after_type(SEM.sx_value(next, ST.sagg_forbidden{}, A.expr_list{SEM.merge_action_exprs(actions)}), next), out, out, create_c(s, False{}, p, out, t, complete1(SV.binds{s, SEM.smode_create{}, SEM.pattern_binds(p), Nil{}, out}, e1), h, e2), rbind_c(ST.SType, Scope(), SEM.sx_value(out, ST.sagg_forbidden{}, A.expr_list{SEM.merge_action_exprs(actions)}), t2 => R.eval_ok{out}, u, out, SL.check_complete(A.expr_list{SEM.merge_action_exprs(actions)}, out, ST.sagg_forbidden{}, u, e3), {==})), hr)
    case SV.Set{+s, +items, +t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_set{items}, s}, of) : Met1(_)
      rest => out2 => hr => rbind_c(Scope(), Scope(), SEM.su_one(s, A.clause_set{items}), next => SEM.su_updates(rest, next), s, out2, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_list{SEM.set_item_exprs(items)}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_list{SEM.set_item_exprs(items)}, s, ST.sagg_forbidden{}, t, e), {==}), hr)
    case SV.Remove{+s, +items, +t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_remove{items}, s}, of) : Met1(_)
      rest => out2 => hr => rbind_c(Scope(), Scope(), SEM.su_one(s, A.clause_remove{items}), next => SEM.su_updates(rest, next), s, out2, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_list{SEM.remove_item_exprs(items)}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_list{SEM.remove_item_exprs(items)}, s, ST.sagg_forbidden{}, t, e), {==}), hr)
    case SV.Delete{+s, detach, +es, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_delete{detach, es}, s}, of) : Met1(_)
      rest => out2 => hr => rbind_c(Scope(), Scope(), SEM.su_one(s, A.clause_delete{detach, es}), next => SEM.su_updates(rest, next), s, out2, rbind_c(ST.SType, Scope(), SEM.delete_check(s, es), t2 => R.eval_ok{s}, ST.st_any{}, s, complete1(SV.deletes{s, es}, e), {==}), hr)
    case SV.Foreach{+s, +x, +e, +us, +t, +inner, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_foreach{x, e, us}, s}, of) : Met1(_)
      rest => out2 => hr => rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, e), tl => SEM.rbind(Scope(), Scope(), SEM.su_updates(us, ST.svar{x, ST.st_elem(tl)} <> s), inside => SEM.su_updates(rest, s)), t, out2, SL.check_complete(e, s, ST.sagg_forbidden{}, t, e1), rbind_c(Scope(), Scope(), SEM.su_updates(us, ST.svar{x, ST.st_elem(t)} <> s), inside => SEM.su_updates(rest, s), inner, out2, complete1(SV.updates{ST.svar{x, ST.st_elem(t)} <> s, us, inner}, e2), hr))
    case SV.UpdatesEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, Nil{}, s}, of) : Met1(_)
      {==}
    case SV.UpdatesMore{s, u, +us, +s1, +out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, u <> us, out}, of) : Met1(_)
      complete1(SV.update{s, u, s1}, e1)(us, out, complete1(SV.updates{s1, us, out}, e2))
    case SV.Updating{n, ctx, s, u, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_updating{u}, out}, of) : Met1(_)
      Unit{}
    case SV.ClausesEnd{n, ctx, s, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, Nil{}, s}, of) : Met1(_)
      Unit{}
    case SV.ClausesMore{n, ctx, s, c, cs, s1, out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, c <> cs, out}, of) : Met1(_)
      Unit{}
    case SV.BranchUnit{n, ctx, outer, cs, s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, None{}}, None{}}, of) : Met1(_)
      Unit{}
    case SV.BranchReturns{n, ctx, outer, cs, pr, s1, post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, Some{pr}}, Some{post}}, of) : Met1(_)
      Unit{}
    case SV.BranchesNone{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, None{}, outer}, of) : Met1(_)
      Unit{}
    case SV.BranchesUnit{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{None{}}, outer}, of) : Met1(_)
      Unit{}
    case SV.BranchesJoin{n, ctx, outer, cols, h, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{Some{cols}}, List.append(&2, ST.SVar, cols, outer)}, of) : Met1(_)
      Unit{}
    case SV.BranchesMore{n, ctx, outer, q, qs, first, post, out, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, q <> qs, first, out}, of) : Met1(_)
      Unit{}
    case SV.Single{n, ctx, cs, s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, None{}, None{}}, of) : Met1(_)
      Unit{}
    case SV.SingleReturns{n, ctx, cs, pr, s1, post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, Some{pr}, SV.columns_of(SEM.projection_has_star(pr), post)}, of) : Met1(_)
      Unit{}
    case SV.UnionEnd{n, ctx, prev, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, Nil{}, prev}, of) : Met1(_)
      Unit{}
    case SV.UnionMore{n, ctx, cs, pr, qs, prev, cols, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, A.query_single{cs, pr} <> qs, prev}, of) : Met1(_)
      Unit{}
    case SV.QuerySingle{n, ctx, cs, pr, cols, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_single{cs, pr}}, of) : Met1(_)
      Unit{}
    case SV.QueryUnion{n, ctx, qs, all, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_union{qs, all}}, of) : Met1(_)
      Unit{}

# --- A derivation n deep is one 1+n deep --------------------------------------------------------

def Up(j: SV.Judgment) -> SV.Judgment:
  match j:
    case SV.clause{n, ctx, s, c, out}:
      SV.clause{1n+n, ctx, s, c, out}
    case SV.clauses{n, ctx, s, cs, out}:
      SV.clauses{1n+n, ctx, s, cs, out}
    case SV.branch{n, ctx, outer, q, post}:
      SV.branch{1n+n, ctx, outer, q, post}
    case SV.branches{n, ctx, outer, qs, first, out}:
      SV.branches{1n+n, ctx, outer, qs, first, out}
    case SV.single{n, ctx, cs, pr, cols}:
      SV.single{1n+n, ctx, cs, pr, cols}
    case SV.union{n, ctx, qs, prev}:
      SV.union{1n+n, ctx, qs, prev}
    case SV.query{n, ctx, q}:
      SV.query{1n+n, ctx, q}
    case _:
      j

def weaken(-j: SV.Judgment, d: SV.Rule<j>) -> SV.Rule<Up(j)>:
  match d:
    case SV.BindEnd{s, m, l, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, Nil{}, l, s}, of) : SV.Rule<Up(_)>
      SV.BindEnd{s, m, l, {==}}
    case SV.NodeNew{s, m, x, d, one, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_node{x, d, one} <> rest, l, out}, of) : SV.Rule<Up(_)>
      SV.NodeNew{s, m, x, d, one, rest, l, out, h, e, {==}}
    case SV.NodeMatched{s, x, d, one, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : SV.Rule<Up(_)>
      SV.NodeMatched{s, x, d, one, t, rest, l, out, h, hk, e, {==}}
    case SV.NodeLinked{s, x, d, one, t, rest, l, out, h, hd, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : SV.Rule<Up(_)>
      SV.NodeLinked{s, x, d, one, t, rest, l, out, h, hd, hk, e, {==}}
    case SV.RelNew{s, m, x, v, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_rel{x, v} <> rest, l, out}, of) : SV.Rule<Up(_)>
      SV.RelNew{s, m, x, v, rest, l, out, h, e, {==}}
    case SV.RelMatched{s, x, t, rest, l, out, h, hl, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out}, of) : SV.Rule<Up(_)>
      SV.RelMatched{s, x, t, rest, l, out, h, hl, hk, e, {==}}
    case SV.RelsMatched{s, x, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, True{}} <> rest, l, out}, of) : SV.Rule<Up(_)>
      SV.RelsMatched{s, x, t, rest, l, out, h, hk, e, {==}}
    case SV.PathNew{s, m, x, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_path{x} <> rest, l, out}, of) : SV.Rule<Up(_)>
      SV.PathNew{s, m, x, rest, l, out, h, e, {==}}
    case SV.DeleteEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, Nil{}}, of) : SV.Rule<Up(_)>
      SV.DeleteEnd{s, {==}}
    case SV.DeleteOne{s, e, es, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, e <> es}, of) : SV.Rule<Up(_)>
      SV.DeleteOne{s, e, es, t, e1, h, e2, {==}}
    case SV.ColumnsEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, Nil{}, Nil{}}, of) : SV.Rule<Up(_)>
      SV.ColumnsEnd{s, {==}}
    case SV.ColumnStar{s, item, rest, cols, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, cols}, of) : SV.Rule<Up(_)>
      SV.ColumnStar{s, item, rest, cols, h, e, {==}}
    case SV.ColumnOf{s, item, rest, t, cols, h, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, ST.svar{SEM.item_column(item), t} <> cols}, of) : SV.Rule<Up(_)>
      SV.ColumnOf{s, item, rest, t, cols, h, e1, e2, {==}}
    case SV.OrdersEnd{s, pairs, keys, g, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, Nil{}}, of) : SV.Rule<Up(_)>
      SV.OrdersEnd{s, pairs, keys, g, {==}}
    case SV.OrderOne{s, pairs, keys, g, e, es, t, h1, e1, h2, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, e <> es}, of) : SV.Rule<Up(_)>
      SV.OrderOne{s, pairs, keys, g, e, es, t, h1, e1, h2, e2, {==}}
    case SV.Project{s, distinct, items, where_expr, order, skip, limit, is_with, cols, h0, e1, h1, e2, h2, h3, e3, h4, h5, of}:
      %Equal.sym(SV.Judgment, j, SV.projection{s, A.cypher_projection{distinct, items, where_expr, order, skip, limit}, is_with, SV.after(SEM.items_have_star(items), s, cols)}, of) : SV.Rule<Up(_)>
      SV.Project{s, distinct, items, where_expr, order, skip, limit, is_with, cols, h0, e1, h1, e2, h2, h3, e3, h4, h5, {==}}
    case SV.ArgsEnd{s, types, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, Nil{}, types}, of) : SV.Rule<Up(_)>
      SV.ArgsEnd{s, types, {==}}
    case SV.ArgUndeclared{s, e, es, t, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, Nil{}}, of) : SV.Rule<Up(_)>
      SV.ArgUndeclared{s, e, es, t, e1, e2, {==}}
    case SV.ArgDeclared{s, e, es, d, ds, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, d <> ds}, of) : SV.Rule<Up(_)>
      SV.ArgDeclared{s, e, es, d, ds, t, e1, h, e2, {==}}
    case SV.Implicit{params, s, ins, types, es, hi, h, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : SV.Rule<Up(_)>
      SV.Implicit{params, s, ins, types, es, hi, h, {==}}
    case SV.Explicit{params, s, ins, types, es, hi, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : SV.Rule<Up(_)>
      SV.Explicit{params, s, ins, types, es, hi, h, e, {==}}
    case SV.Match{n, ctx, s, optional, p, w, t, out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_match{optional, p, w}}, out}, of) : SV.Rule<Up(_)>
      SV.Match{1n+n, ctx, s, optional, p, w, t, out, e1, e2, e3, {==}}
    case SV.MandatoryMatch{n, ctx, s, p, w, t, out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_mandatory_match{p, w}}, out}, of) : SV.Rule<Up(_)>
      SV.MandatoryMatch{1n+n, ctx, s, p, w, t, out, e1, e2, e3, {==}}
    case SV.Unwind{n, ctx, s, e, x, t, e1, h, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, ST.svar{x, ST.st_elem(t)} <> s}, of) : SV.Rule<Up(_)>
      SV.Unwind{1n+n, ctx, s, e, x, t, e1, h, {==}}
    case SV.With{n, ctx, s, pr, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_with{pr}}, out}, of) : SV.Rule<Up(_)>
      SV.With{1n+n, ctx, s, pr, out, e, {==}}
    case SV.CallProc{n, params, procs, standalone, s, ns, name, es, yields, w, p, hm, hy, hf, ho, hk, e1, hb, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, SEM.names_svars(SV.yielded(yields, p), s)}, of) : SV.Rule<Up(_)>
      SV.CallProc{1n+n, params, procs, standalone, s, ns, name, es, yields, w, p, hm, hy, hf, ho, hk, e1, hb, e2, {==}}
    case SV.Subquery{m, ctx, s, tokens, q, out, hp, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{1n+m, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}, of) : SV.Rule<Up(_)>
      SV.Subquery{1n+m, ctx, s, tokens, q, out, hp, weaken(SV.branches{m, ctx, s, SV.branches_of(q), None{}, out}, e), {==}}
    case SV.Create{s, p, out, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_create{p}, out}, of) : SV.Rule<Up(_)>
      SV.Create{s, p, out, t, e1, h, e2, {==}}
    case SV.Merge{s, p, actions, out, t, u, e1, h, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_merge{p, actions}, out}, of) : SV.Rule<Up(_)>
      SV.Merge{s, p, actions, out, t, u, e1, h, e2, e3, {==}}
    case SV.Set{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_set{items}, s}, of) : SV.Rule<Up(_)>
      SV.Set{s, items, t, e, {==}}
    case SV.Remove{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_remove{items}, s}, of) : SV.Rule<Up(_)>
      SV.Remove{s, items, t, e, {==}}
    case SV.Delete{s, detach, es, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_delete{detach, es}, s}, of) : SV.Rule<Up(_)>
      SV.Delete{s, detach, es, e, {==}}
    case SV.Foreach{s, x, e, us, t, inner, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_foreach{x, e, us}, s}, of) : SV.Rule<Up(_)>
      SV.Foreach{s, x, e, us, t, inner, e1, e2, {==}}
    case SV.UpdatesEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, Nil{}, s}, of) : SV.Rule<Up(_)>
      SV.UpdatesEnd{s, {==}}
    case SV.UpdatesMore{s, u, us, s1, out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, u <> us, out}, of) : SV.Rule<Up(_)>
      SV.UpdatesMore{s, u, us, s1, out, e1, e2, {==}}
    case SV.Updating{n, ctx, s, u, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_updating{u}, out}, of) : SV.Rule<Up(_)>
      SV.Updating{1n+n, ctx, s, u, out, e, {==}}
    case SV.ClausesEnd{n, ctx, s, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, Nil{}, s}, of) : SV.Rule<Up(_)>
      SV.ClausesEnd{1n+n, ctx, s, {==}}
    case SV.ClausesMore{n, ctx, s, c, cs, s1, out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, c <> cs, out}, of) : SV.Rule<Up(_)>
      SV.ClausesMore{1n+n, ctx, s, c, cs, s1, out, weaken(SV.clause{n, ctx, s, c, s1}, e1), weaken(SV.clauses{n, ctx, s1, cs, out}, e2), {==}}
    case SV.BranchUnit{n, ctx, outer, cs, s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, None{}}, None{}}, of) : SV.Rule<Up(_)>
      SV.BranchUnit{1n+n, ctx, outer, cs, s1, weaken(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e), {==}}
    case SV.BranchReturns{n, ctx, outer, cs, pr, s1, post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, Some{pr}}, Some{post}}, of) : SV.Rule<Up(_)>
      SV.BranchReturns{1n+n, ctx, outer, cs, pr, s1, post, weaken(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e1), e2, {==}}
    case SV.BranchesNone{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, None{}, outer}, of) : SV.Rule<Up(_)>
      SV.BranchesNone{1n+n, ctx, outer, {==}}
    case SV.BranchesUnit{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{None{}}, outer}, of) : SV.Rule<Up(_)>
      SV.BranchesUnit{1n+n, ctx, outer, {==}}
    case SV.BranchesJoin{n, ctx, outer, cols, h, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{Some{cols}}, List.append(&2, ST.SVar, cols, outer)}, of) : SV.Rule<Up(_)>
      SV.BranchesJoin{1n+n, ctx, outer, cols, h, {==}}
    case SV.BranchesMore{n, ctx, outer, q, qs, first, post, out, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, q <> qs, first, out}, of) : SV.Rule<Up(_)>
      SV.BranchesMore{1n+n, ctx, outer, q, qs, first, post, out, weaken(SV.branch{n, ctx, outer, q, post}, e1), h, weaken(SV.branches{n, ctx, outer, qs, SEM.sub_keep(first, post), out}, e2), {==}}
    case SV.Single{n, ctx, cs, s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, None{}, None{}}, of) : SV.Rule<Up(_)>
      SV.Single{1n+n, ctx, cs, s1, weaken(SV.clauses{n, ctx, Nil{}, cs, s1}, e), {==}}
    case SV.SingleReturns{n, ctx, cs, pr, s1, post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, Some{pr}, SV.columns_of(SEM.projection_has_star(pr), post)}, of) : SV.Rule<Up(_)>
      SV.SingleReturns{1n+n, ctx, cs, pr, s1, post, weaken(SV.clauses{n, ctx, Nil{}, cs, s1}, e1), e2, {==}}
    case SV.UnionEnd{n, ctx, prev, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, Nil{}, prev}, of) : SV.Rule<Up(_)>
      SV.UnionEnd{1n+n, ctx, prev, {==}}
    case SV.UnionMore{n, ctx, cs, pr, qs, prev, cols, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, A.query_single{cs, pr} <> qs, prev}, of) : SV.Rule<Up(_)>
      SV.UnionMore{1n+n, ctx, cs, pr, qs, prev, cols, weaken(SV.single{n, ctx, cs, pr, cols}, e1), h, weaken(SV.union{n, ctx, qs, cols}, e2), {==}}
    case SV.QuerySingle{n, ctx, cs, pr, cols, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_single{cs, pr}}, of) : SV.Rule<Up(_)>
      SV.QuerySingle{1n+n, ctx, cs, pr, cols, weaken(SV.single{n, ctx, cs, pr, cols}, e), {==}}
    case SV.QueryUnion{n, ctx, qs, all, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_union{qs, all}}, of) : SV.Rule<Up(_)>
      SV.QueryUnion{1n+n, ctx, qs, all, weaken(SV.union{n, ctx, qs, None{}}, e), {==}}

# --- depth 0: the check refuses every subquery ---------------------------------------------

def hook_sound_0(ctx: SEM.SCtx, s: Scope(), +tokens: List<&2, T.CypherToken>, out: Scope(), h: {SEM.sem_sub_0(ctx, s, tokens) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{0n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  no_err(Scope(), SV.Rule<SV.clause{0n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>, SEM.serr("SubqueryNestedTooDeep"), out, h)

# --- depth 0: soundness --------------------------------------------------------------------

def clauses_sound_0(cs: List<&2, A.CypherQueryClause>, +ctx: SEM.SCtx, +s: Scope(), +out: Scope(), h: {SEM.sq_clauses(~SEM.sem_sub_0, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clauses{0n, ctx, s, cs, out}>:
  match cs:
    case Nil{}:
      out_eq(z => SV.clauses{0n, ctx, s, Nil{}, z}, s, out, ok_inj(Scope(), s, out, h), SV.ClausesEnd{0n, ctx, s, {==}})
    case +c <> +rest:
      rbind_k(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_0, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_0, rest, ctx, next), out, SV.Rule<SV.clauses{0n, ctx, s, c <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.ClausesMore{0n, ctx, s, c, rest, s1, out, clause_sound(~SEM.sem_sub_0, 0n, hook_sound_0, ctx, s, c, s1, h1), clauses_sound_0(rest, ctx, s1, out, h2), {==}})

def branch_sound_0(q: A.CypherQuery, +ctx: SEM.SCtx, +outer: Scope(), +post: Maybe<&2, Scope()>, h: {SEM.sub_branch(~SEM.sem_sub_0, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}) -> SV.Rule<SV.branch{0n, ctx, outer, q, post}>:
  match q:
    case A.query_single{+cs, None{}}:
      rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_0, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), post, SV.Rule<SV.branch{0n, ctx, outer, A.query_single{cs, None{}}, post}>, h, +s1 => hc => hp =>
        jeq(Maybe<&2, Scope()>, z => SV.branch{0n, ctx, outer, A.query_single{cs, None{}}, z}, None{}, post, ok_inj(Maybe<&2, Scope()>, None{}, post, hp),
          SV.BranchUnit{0n, ctx, outer, cs, s1, clauses_sound_0(cs, ctx, SV.start(cs, outer), s1, hc), {==}}))
    case A.query_single{+cs, Some{+pr}}:
      rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_0, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), post, SV.Rule<SV.branch{0n, ctx, outer, A.query_single{cs, Some{pr}}, post}>, h, +s1 => hc => hp =>
        rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, SV.Rule<SV.branch{0n, ctx, outer, A.query_single{cs, Some{pr}}, post}>, hp, +x => hx => he =>
          jeq(Maybe<&2, Scope()>, z => SV.branch{0n, ctx, outer, A.query_single{cs, Some{pr}}, z}, Some{x}, post, ok_inj(Maybe<&2, Scope()>, Some{x}, post, he),
            SV.BranchReturns{0n, ctx, outer, cs, pr, s1, x, clauses_sound_0(cs, ctx, SV.start(cs, outer), s1, hc), proj_sound(s1, pr, False{}, x, hx), {==}})))
    case A.query_union{qs, all}:
      no_err(Maybe<&2, Scope()>, SV.Rule<SV.branch{0n, ctx, outer, A.query_union{qs, all}, post}>, SEM.serr("InvalidClauseComposition"), post, h)

def branches_sound_0(qs: List<&2, A.CypherQuery>, +ctx: SEM.SCtx, +outer: Scope(), +first: Maybe<&2, Maybe<&2, Scope()>>, +out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_0, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.branches{0n, ctx, outer, qs, first, out}>:
  match qs:
    case Nil{}:
      match first:
        case None{}:
          out_eq(z => SV.branches{0n, ctx, outer, Nil{}, None{}, z}, outer, out, ok_inj(Scope(), outer, out, h), SV.BranchesNone{0n, ctx, outer, {==}})
        case Some{None{}}:
          out_eq(z => SV.branches{0n, ctx, outer, Nil{}, Some{None{}}, z}, outer, out, ok_inj(Scope(), outer, out, h), SV.BranchesUnit{0n, ctx, outer, {==}})
        case Some{Some{+cols}}:
          pick_err_k(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), SEM.serr("VariableAlreadyBound"), R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, out, SV.Rule<SV.branches{0n, ctx, outer, Nil{}, Some{Some{cols}}, out}>, h, hb => ho =>
            out_eq(z => SV.branches{0n, ctx, outer, Nil{}, Some{Some{cols}}, z}, List.append(&2, ST.SVar, cols, outer), out, ok_inj(Scope(), List.append(&2, ST.SVar, cols, outer), out, ho), SV.BranchesJoin{0n, ctx, outer, cols, hb, {==}}))
    case +q <> +rest:
      rbind_k(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_0, ctx, outer, q), +post => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_0, rest, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), out, SV.Rule<SV.branches{0n, ctx, outer, q <> rest, first, out}>, h, +post => hb => h2 =>
        pick_ok_k(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_0, rest, ctx, outer, SEM.sub_keep(first, post)), SEM.serr("DifferentColumnsInUnion"), out, SV.Rule<SV.branches{0n, ctx, outer, q <> rest, first, out}>, h2, ha => h3 =>
          SV.BranchesMore{0n, ctx, outer, q, rest, first, post, out, branch_sound_0(q, ctx, outer, post, hb), ha, branches_sound_0(rest, ctx, outer, SEM.sub_keep(first, post), out, h3), {==}}))

def subq_sound_0(parsed: Maybe<&2, A.CypherQuery>, +ctx: SEM.SCtx, +s: Scope(), tokens: List<&2, T.CypherToken>, +out: Scope(), hp: {SEM.sub_parse(tokens) == parsed : Maybe<&2, A.CypherQuery>}, h: {SEM.sub_check_query(~SEM.sem_sub_0, ctx, s, parsed) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{1n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  match parsed:
    case None{}:
      no_err(Scope(), SV.Rule<SV.clause{1n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>, SEM.serr("InvalidSyntax"), out, h)
    case Some{A.query_single{+cs, +pr}}:
      SV.Subquery{0n, ctx, s, tokens, A.query_single{cs, pr}, out, hp, branches_sound_0([A.query_single{cs, pr}], ctx, s, None{}, out, h), {==}}
    case Some{A.query_union{+qs, +all}}:
      SV.Subquery{0n, ctx, s, tokens, A.query_union{qs, all}, out, hp, branches_sound_0(qs, ctx, s, None{}, out, h), {==}}

def hook_sound_1(ctx: SEM.SCtx, s: Scope(), +tokens: List<&2, T.CypherToken>, out: Scope(), h: {SEM.sem_sub_1(ctx, s, tokens) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{1n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  subq_sound_0(SEM.sub_parse(tokens), ctx, s, tokens, out, {==}, h)

# --- depth 0: completeness ----------------------------------------------------------------------

def Met_0(j: SV.Judgment) -> Type:
  match j:
    case SV.clause{n, ctx, s, c, out}:
      @hn: {n == 0n : Nat} -> {SEM.sq_clause(~SEM.sem_sub_0, ctx, s, c) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.clauses{n, ctx, s, cs, out}:
      @hn: {n == 0n : Nat} -> {SEM.sq_clauses(~SEM.sem_sub_0, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.branch{n, ctx, outer, q, post}:
      @hn: {n == 0n : Nat} -> {SEM.sub_branch(~SEM.sem_sub_0, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}
    case SV.branches{n, ctx, outer, qs, first, out}:
      @hn: {n == 0n : Nat} -> {SEM.sub_branches(~SEM.sem_sub_0, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.single{n, ctx, cs, pr, cols}:
      @hn: {n == 0n : Nat} -> {SEM.sq_single(~SEM.sem_sub_0, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>}
    case SV.union{n, ctx, qs, prev}:
      @hn: {n == 0n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_0, qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case SV.query{n, ctx, q}:
      @hn: {n == 0n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_query(~SEM.sem_sub_0, ctx, q) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case _:
      Unit

def union_step_0(+ctx: SEM.SCtx, +cs: List<&2, A.CypherQueryClause>, +pr: Maybe<&2, A.CypherProjection>, +qs: List<&2, A.CypherQuery>, +prev: Cols(), +cols: Cols(),
  hs: {SEM.sq_single(~SEM.sem_sub_0, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>},
  hc: {SEM.columns_match(prev, cols) == True{} : Bool},
  r: Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_0, qs, ctx, cols) == R.eval_ok{x} : R.CypherEval<Cols()>}>
) -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_0, A.query_single{cs, pr} <> qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>:
  match r:
    case (+x, hx):
      (x, rbind_c(Cols(), Cols(), SEM.sq_branch(~SEM.sem_sub_0, ctx, A.query_single{cs, pr}), +columns => Bool.pick(R.CypherEval<Cols()>, SEM.columns_match(prev, columns), SEM.sq_union(~SEM.sem_sub_0, qs, ctx, columns), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), cols, x, hs,
        pick_c(Cols(), SEM.columns_match(prev, cols), SEM.sq_union(~SEM.sem_sub_0, qs, ctx, cols), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, x, hc, hx)))

def subq_c_0(q: A.CypherQuery, -ctx: SEM.SCtx, -s: Scope(), -out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_0, SV.branches_of(q), ctx, s, None{}) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> {SEM.sub_check_query(~SEM.sem_sub_0, ctx, s, Some{q}) == R.eval_ok{out} : R.CypherEval<Scope()>}:
  match q:
    case A.query_single{cs, pr}:
      h
    case A.query_union{qs, all}:
      h
def complete_0(-j: SV.Judgment, d: SV.Rule<j>) -> Met_0(j):
  match d:
    case SV.BindEnd{s, m, l, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, Nil{}, l, s}, of) : Met_0(_)
      Unit{}
    case SV.NodeNew{s, m, x, d, one, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_0(_)
      Unit{}
    case SV.NodeMatched{s, x, d, one, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_0(_)
      Unit{}
    case SV.NodeLinked{s, x, d, one, t, rest, l, out, h, hd, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_0(_)
      Unit{}
    case SV.RelNew{s, m, x, v, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_rel{x, v} <> rest, l, out}, of) : Met_0(_)
      Unit{}
    case SV.RelMatched{s, x, t, rest, l, out, h, hl, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out}, of) : Met_0(_)
      Unit{}
    case SV.RelsMatched{s, x, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, True{}} <> rest, l, out}, of) : Met_0(_)
      Unit{}
    case SV.PathNew{s, m, x, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_path{x} <> rest, l, out}, of) : Met_0(_)
      Unit{}
    case SV.DeleteEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, Nil{}}, of) : Met_0(_)
      Unit{}
    case SV.DeleteOne{s, e, es, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, e <> es}, of) : Met_0(_)
      Unit{}
    case SV.ColumnsEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, Nil{}, Nil{}}, of) : Met_0(_)
      Unit{}
    case SV.ColumnStar{s, item, rest, cols, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, cols}, of) : Met_0(_)
      Unit{}
    case SV.ColumnOf{s, item, rest, t, cols, h, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, ST.svar{SEM.item_column(item), t} <> cols}, of) : Met_0(_)
      Unit{}
    case SV.OrdersEnd{s, pairs, keys, g, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, Nil{}}, of) : Met_0(_)
      Unit{}
    case SV.OrderOne{s, pairs, keys, g, e, es, t, h1, e1, h2, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, e <> es}, of) : Met_0(_)
      Unit{}
    case SV.Project{s, distinct, items, where_expr, order, skip, limit, is_with, cols, h0, e1, h1, e2, h2, h3, e3, h4, h5, of}:
      %Equal.sym(SV.Judgment, j, SV.projection{s, A.cypher_projection{distinct, items, where_expr, order, skip, limit}, is_with, SV.after(SEM.items_have_star(items), s, cols)}, of) : Met_0(_)
      Unit{}
    case SV.ArgsEnd{s, types, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, Nil{}, types}, of) : Met_0(_)
      Unit{}
    case SV.ArgUndeclared{s, e, es, t, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, Nil{}}, of) : Met_0(_)
      Unit{}
    case SV.ArgDeclared{s, e, es, d, ds, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, d <> ds}, of) : Met_0(_)
      Unit{}
    case SV.Implicit{params, s, ins, types, es, hi, h, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_0(_)
      Unit{}
    case SV.Explicit{params, s, ins, types, es, hi, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_0(_)
      Unit{}
    case SV.Match{n, ctx, +s, optional, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_match{optional, p, w}}, out}, of) : Met_0(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.MandatoryMatch{n, ctx, +s, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_mandatory_match{p, w}}, out}, of) : Met_0(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.Unwind{n, ctx, +s, +e, +x, +t, e1, h, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, ST.svar{x, ST.st_elem(t)} <> s}, of) : Met_0(_)
      hn => rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, e), t2 => Bool.pick(R.CypherEval<Scope()>, SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t2)} <> s}), t, ST.svar{x, ST.st_elem(t)} <> s, SL.check_complete(e, s, ST.sagg_forbidden{}, t, e1), pick_cf(Scope(), SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t)} <> s}, ST.svar{x, ST.st_elem(t)} <> s, none_has(x, s, h), {==}))
    case SV.With{n, ctx, s, pr, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_with{pr}}, out}, of) : Met_0(_)
      hn => complete1(SV.projection{s, pr, True{}, out}, e)
    case SV.CallProc{n, +params, +procs, +standalone, +s, +ns, +name, +es, +yields, +w, +p, hm, hy, hf, ho, hk, e1, hb, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, SEM.names_svars(SV.yielded(yields, p), s)}, of) : Met_0(_)
      hn => pick_c(Scope(), Bool.or(standalone, Bool.not(SV.implicit(es))), Bool.pick(R.CypherEval<Scope()>, Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}), R.eval_error{SEM.serr("InvalidArgumentPassingMode")}, SEM.names_svars(SV.yielded(yields, p), s), hm, pick_c(Scope(), Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}, SEM.names_svars(SV.yielded(yields, p), s), hy, at_c(Maybe<&2, PE.CypherProcedure>, Scope(), z => SEM.sc_call_found(standalone, z, params, s, es, yields, w), PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), Some{p}, SEM.names_svars(SV.yielded(yields, p), s), hf, pick_cf(Scope(), Bool.and(Bool.and(Bool.not(standalone), SEM.yields_none(yields)), Bool.not(SEM.yields_none_outputs(SV.outputs(p)))), R.eval_error{SEM.serr("UndefinedVariable")}, Bool.pick(R.CypherEval<Scope()>, SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}), SEM.names_svars(SV.yielded(yields, p), s), ho, pick_c(Scope(), SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}, SEM.names_svars(SV.yielded(yields, p), s), hk, rbind_c(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w), ST.st_any{}, SEM.names_svars(SV.yielded(yields, p), s), complete1(SV.arguments{params, s, SV.inputs(p), SV.input_types(p), es}, e1), pick_cf(Scope(), SV.rebinds(SV.yielded(yields, p), s), R.eval_error{SEM.serr("VariableAlreadyBound")}, SEM.after_type(SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), SEM.names_svars(SV.yielded(yields, p), s)), SEM.names_svars(SV.yielded(yields, p), s), hb, rbind_c(ST.SType, Scope(), SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), t2 => R.eval_ok{SEM.names_svars(SV.yielded(yields, p), s)}, ST.st_bool{}, SEM.names_svars(SV.yielded(yields, p), s), where_complete(SEM.names_svars(SV.yielded(yields, p), s), w, e2), {==}))))))))
    case SV.Subquery{m, ctx, s, tokens, q, out, hp, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{1n+m, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}, of) : Met_0(_)
      hn => succ_zero({SEM.sq_clause(~SEM.sem_sub_0, ctx, s, A.clause_reading{A.clause_subquery{tokens}}) == R.eval_ok{out} : R.CypherEval<Scope()>}, m, hn)
    case SV.Create{s, p, out, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_create{p}, out}, of) : Met_0(_)
      Unit{}
    case SV.Merge{s, p, actions, out, t, u, e1, h, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_merge{p, actions}, out}, of) : Met_0(_)
      Unit{}
    case SV.Set{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_set{items}, s}, of) : Met_0(_)
      Unit{}
    case SV.Remove{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_remove{items}, s}, of) : Met_0(_)
      Unit{}
    case SV.Delete{s, detach, es, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_delete{detach, es}, s}, of) : Met_0(_)
      Unit{}
    case SV.Foreach{s, x, e, us, t, inner, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_foreach{x, e, us}, s}, of) : Met_0(_)
      Unit{}
    case SV.UpdatesEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, Nil{}, s}, of) : Met_0(_)
      Unit{}
    case SV.UpdatesMore{s, u, us, s1, out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, u <> us, out}, of) : Met_0(_)
      Unit{}
    case SV.Updating{n, ctx, s, u, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_updating{u}, out}, of) : Met_0(_)
      hn => complete1(SV.updates{s, [u], out}, e)
    case SV.ClausesEnd{n, ctx, s, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, Nil{}, s}, of) : Met_0(_)
      hn => {==}
    case SV.ClausesMore{n, +ctx, +s, +c, +cs, +s1, +out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, c <> cs, out}, of) : Met_0(_)
      +hn => rbind_c(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_0, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_0, cs, ctx, next), s1, out, complete_0(SV.clause{n, ctx, s, c, s1}, e1)(hn), complete_0(SV.clauses{n, ctx, s1, cs, out}, e2)(hn))
    case SV.BranchUnit{n, +ctx, +outer, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, None{}}, None{}}, of) : Met_0(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_0, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), s1, None{}, complete_0(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e)(hn), {==})
    case SV.BranchReturns{n, +ctx, +outer, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, Some{pr}}, Some{post}}, of) : Met_0(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_0, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), s1, Some{post}, complete_0(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e1)(hn), rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, Some{post}, complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.BranchesNone{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, None{}, outer}, of) : Met_0(_)
      hn => {==}
    case SV.BranchesUnit{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{None{}}, outer}, of) : Met_0(_)
      hn => {==}
    case SV.BranchesJoin{n, ctx, +outer, +cols, h, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{Some{cols}}, List.append(&2, ST.SVar, cols, outer)}, of) : Met_0(_)
      hn => pick_cf(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, List.append(&2, ST.SVar, cols, outer), h, {==})
    case SV.BranchesMore{n, +ctx, +outer, +q, +qs, +first, +post, +out, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, q <> qs, first, out}, of) : Met_0(_)
      +hn => rbind_c(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_0, ctx, outer, q), +post2 => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post2), SEM.sub_branches(~SEM.sem_sub_0, qs, ctx, outer, SEM.sub_keep(first, post2)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), post, out, complete_0(SV.branch{n, ctx, outer, q, post}, e1)(hn), pick_c(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_0, qs, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, out, h, complete_0(SV.branches{n, ctx, outer, qs, SEM.sub_keep(first, post), out}, e2)(hn)))
    case SV.Single{n, +ctx, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, None{}, None{}}, of) : Met_0(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_0, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, None{}), s1, None{}, complete_0(SV.clauses{n, ctx, Nil{}, cs, s1}, e)(hn), {==})
    case SV.SingleReturns{n, +ctx, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, Some{pr}, SV.columns_of(SEM.projection_has_star(pr), post)}, of) : Met_0(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_0, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, Some{pr}), s1, SV.columns_of(SEM.projection_has_star(pr), post), complete_0(SV.clauses{n, ctx, Nil{}, cs, s1}, e1)(hn), rbind_c(Scope(), Cols(), SEM.sproj(s1, pr, False{}), post2 => R.eval_ok{Bool.pick(Cols(), SEM.projection_has_star(pr), None{}, Some{SEM.scope_names(post2)})}, post, SV.columns_of(SEM.projection_has_star(pr), post), complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.UnionEnd{n, ctx, prev, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, Nil{}, prev}, of) : Met_0(_)
      hn => (prev, {==})
    case SV.UnionMore{n, +ctx, +cs, +pr, +qs, prev, +cols, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, A.query_single{cs, pr} <> qs, prev}, of) : Met_0(_)
      +hn => union_step_0(ctx, cs, pr, qs, prev, cols, complete_0(SV.single{n, ctx, cs, pr, cols}, e1)(hn), h, complete_0(SV.union{n, ctx, qs, cols}, e2)(hn))
    case SV.QuerySingle{n, ctx, cs, pr, +cols, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_single{cs, pr}}, of) : Met_0(_)
      hn => (cols, complete_0(SV.single{n, ctx, cs, pr, cols}, e)(hn))
    case SV.QueryUnion{n, ctx, qs, all, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_union{qs, all}}, of) : Met_0(_)
      hn => complete_0(SV.union{n, ctx, qs, None{}}, e)(hn)

# --- depth 1: soundness --------------------------------------------------------------------

def clauses_sound_1(cs: List<&2, A.CypherQueryClause>, +ctx: SEM.SCtx, +s: Scope(), +out: Scope(), h: {SEM.sq_clauses(~SEM.sem_sub_1, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clauses{1n, ctx, s, cs, out}>:
  match cs:
    case Nil{}:
      out_eq(z => SV.clauses{1n, ctx, s, Nil{}, z}, s, out, ok_inj(Scope(), s, out, h), SV.ClausesEnd{1n, ctx, s, {==}})
    case +c <> +rest:
      rbind_k(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_1, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_1, rest, ctx, next), out, SV.Rule<SV.clauses{1n, ctx, s, c <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.ClausesMore{1n, ctx, s, c, rest, s1, out, clause_sound(~SEM.sem_sub_1, 1n, hook_sound_1, ctx, s, c, s1, h1), clauses_sound_1(rest, ctx, s1, out, h2), {==}})

def branch_sound_1(q: A.CypherQuery, +ctx: SEM.SCtx, +outer: Scope(), +post: Maybe<&2, Scope()>, h: {SEM.sub_branch(~SEM.sem_sub_1, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}) -> SV.Rule<SV.branch{1n, ctx, outer, q, post}>:
  match q:
    case A.query_single{+cs, None{}}:
      rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_1, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), post, SV.Rule<SV.branch{1n, ctx, outer, A.query_single{cs, None{}}, post}>, h, +s1 => hc => hp =>
        jeq(Maybe<&2, Scope()>, z => SV.branch{1n, ctx, outer, A.query_single{cs, None{}}, z}, None{}, post, ok_inj(Maybe<&2, Scope()>, None{}, post, hp),
          SV.BranchUnit{1n, ctx, outer, cs, s1, clauses_sound_1(cs, ctx, SV.start(cs, outer), s1, hc), {==}}))
    case A.query_single{+cs, Some{+pr}}:
      rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_1, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), post, SV.Rule<SV.branch{1n, ctx, outer, A.query_single{cs, Some{pr}}, post}>, h, +s1 => hc => hp =>
        rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, SV.Rule<SV.branch{1n, ctx, outer, A.query_single{cs, Some{pr}}, post}>, hp, +x => hx => he =>
          jeq(Maybe<&2, Scope()>, z => SV.branch{1n, ctx, outer, A.query_single{cs, Some{pr}}, z}, Some{x}, post, ok_inj(Maybe<&2, Scope()>, Some{x}, post, he),
            SV.BranchReturns{1n, ctx, outer, cs, pr, s1, x, clauses_sound_1(cs, ctx, SV.start(cs, outer), s1, hc), proj_sound(s1, pr, False{}, x, hx), {==}})))
    case A.query_union{qs, all}:
      no_err(Maybe<&2, Scope()>, SV.Rule<SV.branch{1n, ctx, outer, A.query_union{qs, all}, post}>, SEM.serr("InvalidClauseComposition"), post, h)

def branches_sound_1(qs: List<&2, A.CypherQuery>, +ctx: SEM.SCtx, +outer: Scope(), +first: Maybe<&2, Maybe<&2, Scope()>>, +out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_1, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.branches{1n, ctx, outer, qs, first, out}>:
  match qs:
    case Nil{}:
      match first:
        case None{}:
          out_eq(z => SV.branches{1n, ctx, outer, Nil{}, None{}, z}, outer, out, ok_inj(Scope(), outer, out, h), SV.BranchesNone{1n, ctx, outer, {==}})
        case Some{None{}}:
          out_eq(z => SV.branches{1n, ctx, outer, Nil{}, Some{None{}}, z}, outer, out, ok_inj(Scope(), outer, out, h), SV.BranchesUnit{1n, ctx, outer, {==}})
        case Some{Some{+cols}}:
          pick_err_k(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), SEM.serr("VariableAlreadyBound"), R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, out, SV.Rule<SV.branches{1n, ctx, outer, Nil{}, Some{Some{cols}}, out}>, h, hb => ho =>
            out_eq(z => SV.branches{1n, ctx, outer, Nil{}, Some{Some{cols}}, z}, List.append(&2, ST.SVar, cols, outer), out, ok_inj(Scope(), List.append(&2, ST.SVar, cols, outer), out, ho), SV.BranchesJoin{1n, ctx, outer, cols, hb, {==}}))
    case +q <> +rest:
      rbind_k(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_1, ctx, outer, q), +post => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_1, rest, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), out, SV.Rule<SV.branches{1n, ctx, outer, q <> rest, first, out}>, h, +post => hb => h2 =>
        pick_ok_k(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_1, rest, ctx, outer, SEM.sub_keep(first, post)), SEM.serr("DifferentColumnsInUnion"), out, SV.Rule<SV.branches{1n, ctx, outer, q <> rest, first, out}>, h2, ha => h3 =>
          SV.BranchesMore{1n, ctx, outer, q, rest, first, post, out, branch_sound_1(q, ctx, outer, post, hb), ha, branches_sound_1(rest, ctx, outer, SEM.sub_keep(first, post), out, h3), {==}}))

def subq_sound_1(parsed: Maybe<&2, A.CypherQuery>, +ctx: SEM.SCtx, +s: Scope(), tokens: List<&2, T.CypherToken>, +out: Scope(), hp: {SEM.sub_parse(tokens) == parsed : Maybe<&2, A.CypherQuery>}, h: {SEM.sub_check_query(~SEM.sem_sub_1, ctx, s, parsed) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{2n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  match parsed:
    case None{}:
      no_err(Scope(), SV.Rule<SV.clause{2n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>, SEM.serr("InvalidSyntax"), out, h)
    case Some{A.query_single{+cs, +pr}}:
      SV.Subquery{1n, ctx, s, tokens, A.query_single{cs, pr}, out, hp, branches_sound_1([A.query_single{cs, pr}], ctx, s, None{}, out, h), {==}}
    case Some{A.query_union{+qs, +all}}:
      SV.Subquery{1n, ctx, s, tokens, A.query_union{qs, all}, out, hp, branches_sound_1(qs, ctx, s, None{}, out, h), {==}}

def hook_sound_2(ctx: SEM.SCtx, s: Scope(), +tokens: List<&2, T.CypherToken>, out: Scope(), h: {SEM.sem_sub_2(ctx, s, tokens) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{2n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  subq_sound_1(SEM.sub_parse(tokens), ctx, s, tokens, out, {==}, h)

# --- depth 1: completeness ----------------------------------------------------------------------

def Met_1(j: SV.Judgment) -> Type:
  match j:
    case SV.clause{n, ctx, s, c, out}:
      @hn: {n == 1n : Nat} -> {SEM.sq_clause(~SEM.sem_sub_1, ctx, s, c) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.clauses{n, ctx, s, cs, out}:
      @hn: {n == 1n : Nat} -> {SEM.sq_clauses(~SEM.sem_sub_1, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.branch{n, ctx, outer, q, post}:
      @hn: {n == 1n : Nat} -> {SEM.sub_branch(~SEM.sem_sub_1, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}
    case SV.branches{n, ctx, outer, qs, first, out}:
      @hn: {n == 1n : Nat} -> {SEM.sub_branches(~SEM.sem_sub_1, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.single{n, ctx, cs, pr, cols}:
      @hn: {n == 1n : Nat} -> {SEM.sq_single(~SEM.sem_sub_1, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>}
    case SV.union{n, ctx, qs, prev}:
      @hn: {n == 1n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_1, qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case SV.query{n, ctx, q}:
      @hn: {n == 1n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_query(~SEM.sem_sub_1, ctx, q) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case _:
      Unit

def union_step_1(+ctx: SEM.SCtx, +cs: List<&2, A.CypherQueryClause>, +pr: Maybe<&2, A.CypherProjection>, +qs: List<&2, A.CypherQuery>, +prev: Cols(), +cols: Cols(),
  hs: {SEM.sq_single(~SEM.sem_sub_1, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>},
  hc: {SEM.columns_match(prev, cols) == True{} : Bool},
  r: Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_1, qs, ctx, cols) == R.eval_ok{x} : R.CypherEval<Cols()>}>
) -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_1, A.query_single{cs, pr} <> qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>:
  match r:
    case (+x, hx):
      (x, rbind_c(Cols(), Cols(), SEM.sq_branch(~SEM.sem_sub_1, ctx, A.query_single{cs, pr}), +columns => Bool.pick(R.CypherEval<Cols()>, SEM.columns_match(prev, columns), SEM.sq_union(~SEM.sem_sub_1, qs, ctx, columns), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), cols, x, hs,
        pick_c(Cols(), SEM.columns_match(prev, cols), SEM.sq_union(~SEM.sem_sub_1, qs, ctx, cols), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, x, hc, hx)))

def subq_c_1(q: A.CypherQuery, -ctx: SEM.SCtx, -s: Scope(), -out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_1, SV.branches_of(q), ctx, s, None{}) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> {SEM.sub_check_query(~SEM.sem_sub_1, ctx, s, Some{q}) == R.eval_ok{out} : R.CypherEval<Scope()>}:
  match q:
    case A.query_single{cs, pr}:
      h
    case A.query_union{qs, all}:
      h
def complete_1(-j: SV.Judgment, d: SV.Rule<j>) -> Met_1(j):
  match d:
    case SV.BindEnd{s, m, l, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, Nil{}, l, s}, of) : Met_1(_)
      Unit{}
    case SV.NodeNew{s, m, x, d, one, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_1(_)
      Unit{}
    case SV.NodeMatched{s, x, d, one, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_1(_)
      Unit{}
    case SV.NodeLinked{s, x, d, one, t, rest, l, out, h, hd, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_1(_)
      Unit{}
    case SV.RelNew{s, m, x, v, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_rel{x, v} <> rest, l, out}, of) : Met_1(_)
      Unit{}
    case SV.RelMatched{s, x, t, rest, l, out, h, hl, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out}, of) : Met_1(_)
      Unit{}
    case SV.RelsMatched{s, x, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, True{}} <> rest, l, out}, of) : Met_1(_)
      Unit{}
    case SV.PathNew{s, m, x, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_path{x} <> rest, l, out}, of) : Met_1(_)
      Unit{}
    case SV.DeleteEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, Nil{}}, of) : Met_1(_)
      Unit{}
    case SV.DeleteOne{s, e, es, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, e <> es}, of) : Met_1(_)
      Unit{}
    case SV.ColumnsEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, Nil{}, Nil{}}, of) : Met_1(_)
      Unit{}
    case SV.ColumnStar{s, item, rest, cols, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, cols}, of) : Met_1(_)
      Unit{}
    case SV.ColumnOf{s, item, rest, t, cols, h, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, ST.svar{SEM.item_column(item), t} <> cols}, of) : Met_1(_)
      Unit{}
    case SV.OrdersEnd{s, pairs, keys, g, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, Nil{}}, of) : Met_1(_)
      Unit{}
    case SV.OrderOne{s, pairs, keys, g, e, es, t, h1, e1, h2, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, e <> es}, of) : Met_1(_)
      Unit{}
    case SV.Project{s, distinct, items, where_expr, order, skip, limit, is_with, cols, h0, e1, h1, e2, h2, h3, e3, h4, h5, of}:
      %Equal.sym(SV.Judgment, j, SV.projection{s, A.cypher_projection{distinct, items, where_expr, order, skip, limit}, is_with, SV.after(SEM.items_have_star(items), s, cols)}, of) : Met_1(_)
      Unit{}
    case SV.ArgsEnd{s, types, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, Nil{}, types}, of) : Met_1(_)
      Unit{}
    case SV.ArgUndeclared{s, e, es, t, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, Nil{}}, of) : Met_1(_)
      Unit{}
    case SV.ArgDeclared{s, e, es, d, ds, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, d <> ds}, of) : Met_1(_)
      Unit{}
    case SV.Implicit{params, s, ins, types, es, hi, h, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_1(_)
      Unit{}
    case SV.Explicit{params, s, ins, types, es, hi, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_1(_)
      Unit{}
    case SV.Match{n, ctx, +s, optional, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_match{optional, p, w}}, out}, of) : Met_1(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.MandatoryMatch{n, ctx, +s, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_mandatory_match{p, w}}, out}, of) : Met_1(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.Unwind{n, ctx, +s, +e, +x, +t, e1, h, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, ST.svar{x, ST.st_elem(t)} <> s}, of) : Met_1(_)
      hn => rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, e), t2 => Bool.pick(R.CypherEval<Scope()>, SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t2)} <> s}), t, ST.svar{x, ST.st_elem(t)} <> s, SL.check_complete(e, s, ST.sagg_forbidden{}, t, e1), pick_cf(Scope(), SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t)} <> s}, ST.svar{x, ST.st_elem(t)} <> s, none_has(x, s, h), {==}))
    case SV.With{n, ctx, s, pr, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_with{pr}}, out}, of) : Met_1(_)
      hn => complete1(SV.projection{s, pr, True{}, out}, e)
    case SV.CallProc{n, +params, +procs, +standalone, +s, +ns, +name, +es, +yields, +w, +p, hm, hy, hf, ho, hk, e1, hb, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, SEM.names_svars(SV.yielded(yields, p), s)}, of) : Met_1(_)
      hn => pick_c(Scope(), Bool.or(standalone, Bool.not(SV.implicit(es))), Bool.pick(R.CypherEval<Scope()>, Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}), R.eval_error{SEM.serr("InvalidArgumentPassingMode")}, SEM.names_svars(SV.yielded(yields, p), s), hm, pick_c(Scope(), Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}, SEM.names_svars(SV.yielded(yields, p), s), hy, at_c(Maybe<&2, PE.CypherProcedure>, Scope(), z => SEM.sc_call_found(standalone, z, params, s, es, yields, w), PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), Some{p}, SEM.names_svars(SV.yielded(yields, p), s), hf, pick_cf(Scope(), Bool.and(Bool.and(Bool.not(standalone), SEM.yields_none(yields)), Bool.not(SEM.yields_none_outputs(SV.outputs(p)))), R.eval_error{SEM.serr("UndefinedVariable")}, Bool.pick(R.CypherEval<Scope()>, SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}), SEM.names_svars(SV.yielded(yields, p), s), ho, pick_c(Scope(), SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}, SEM.names_svars(SV.yielded(yields, p), s), hk, rbind_c(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w), ST.st_any{}, SEM.names_svars(SV.yielded(yields, p), s), complete1(SV.arguments{params, s, SV.inputs(p), SV.input_types(p), es}, e1), pick_cf(Scope(), SV.rebinds(SV.yielded(yields, p), s), R.eval_error{SEM.serr("VariableAlreadyBound")}, SEM.after_type(SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), SEM.names_svars(SV.yielded(yields, p), s)), SEM.names_svars(SV.yielded(yields, p), s), hb, rbind_c(ST.SType, Scope(), SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), t2 => R.eval_ok{SEM.names_svars(SV.yielded(yields, p), s)}, ST.st_bool{}, SEM.names_svars(SV.yielded(yields, p), s), where_complete(SEM.names_svars(SV.yielded(yields, p), s), w, e2), {==}))))))))
    case SV.Subquery{m, +ctx, +s, tokens, +q, +out, hp, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{1n+m, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}, of) : Met_1(_)
      hn => at_c(Maybe<&2, A.CypherQuery>, Scope(), z => SEM.sub_check_query(~SEM.sem_sub_0, ctx, s, z), SEM.sub_parse(tokens), Some{q}, out, hp, subq_c_0(q, ctx, s, out, complete_0(SV.branches{m, ctx, s, SV.branches_of(q), None{}, out}, e)(succ_inj(m, 0n, hn))))
    case SV.Create{s, p, out, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_create{p}, out}, of) : Met_1(_)
      Unit{}
    case SV.Merge{s, p, actions, out, t, u, e1, h, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_merge{p, actions}, out}, of) : Met_1(_)
      Unit{}
    case SV.Set{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_set{items}, s}, of) : Met_1(_)
      Unit{}
    case SV.Remove{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_remove{items}, s}, of) : Met_1(_)
      Unit{}
    case SV.Delete{s, detach, es, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_delete{detach, es}, s}, of) : Met_1(_)
      Unit{}
    case SV.Foreach{s, x, e, us, t, inner, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_foreach{x, e, us}, s}, of) : Met_1(_)
      Unit{}
    case SV.UpdatesEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, Nil{}, s}, of) : Met_1(_)
      Unit{}
    case SV.UpdatesMore{s, u, us, s1, out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, u <> us, out}, of) : Met_1(_)
      Unit{}
    case SV.Updating{n, ctx, s, u, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_updating{u}, out}, of) : Met_1(_)
      hn => complete1(SV.updates{s, [u], out}, e)
    case SV.ClausesEnd{n, ctx, s, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, Nil{}, s}, of) : Met_1(_)
      hn => {==}
    case SV.ClausesMore{n, +ctx, +s, +c, +cs, +s1, +out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, c <> cs, out}, of) : Met_1(_)
      +hn => rbind_c(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_1, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_1, cs, ctx, next), s1, out, complete_1(SV.clause{n, ctx, s, c, s1}, e1)(hn), complete_1(SV.clauses{n, ctx, s1, cs, out}, e2)(hn))
    case SV.BranchUnit{n, +ctx, +outer, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, None{}}, None{}}, of) : Met_1(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_1, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), s1, None{}, complete_1(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e)(hn), {==})
    case SV.BranchReturns{n, +ctx, +outer, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, Some{pr}}, Some{post}}, of) : Met_1(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_1, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), s1, Some{post}, complete_1(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e1)(hn), rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, Some{post}, complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.BranchesNone{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, None{}, outer}, of) : Met_1(_)
      hn => {==}
    case SV.BranchesUnit{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{None{}}, outer}, of) : Met_1(_)
      hn => {==}
    case SV.BranchesJoin{n, ctx, +outer, +cols, h, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{Some{cols}}, List.append(&2, ST.SVar, cols, outer)}, of) : Met_1(_)
      hn => pick_cf(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, List.append(&2, ST.SVar, cols, outer), h, {==})
    case SV.BranchesMore{n, +ctx, +outer, +q, +qs, +first, +post, +out, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, q <> qs, first, out}, of) : Met_1(_)
      +hn => rbind_c(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_1, ctx, outer, q), +post2 => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post2), SEM.sub_branches(~SEM.sem_sub_1, qs, ctx, outer, SEM.sub_keep(first, post2)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), post, out, complete_1(SV.branch{n, ctx, outer, q, post}, e1)(hn), pick_c(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_1, qs, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, out, h, complete_1(SV.branches{n, ctx, outer, qs, SEM.sub_keep(first, post), out}, e2)(hn)))
    case SV.Single{n, +ctx, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, None{}, None{}}, of) : Met_1(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_1, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, None{}), s1, None{}, complete_1(SV.clauses{n, ctx, Nil{}, cs, s1}, e)(hn), {==})
    case SV.SingleReturns{n, +ctx, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, Some{pr}, SV.columns_of(SEM.projection_has_star(pr), post)}, of) : Met_1(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_1, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, Some{pr}), s1, SV.columns_of(SEM.projection_has_star(pr), post), complete_1(SV.clauses{n, ctx, Nil{}, cs, s1}, e1)(hn), rbind_c(Scope(), Cols(), SEM.sproj(s1, pr, False{}), post2 => R.eval_ok{Bool.pick(Cols(), SEM.projection_has_star(pr), None{}, Some{SEM.scope_names(post2)})}, post, SV.columns_of(SEM.projection_has_star(pr), post), complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.UnionEnd{n, ctx, prev, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, Nil{}, prev}, of) : Met_1(_)
      hn => (prev, {==})
    case SV.UnionMore{n, +ctx, +cs, +pr, +qs, prev, +cols, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, A.query_single{cs, pr} <> qs, prev}, of) : Met_1(_)
      +hn => union_step_1(ctx, cs, pr, qs, prev, cols, complete_1(SV.single{n, ctx, cs, pr, cols}, e1)(hn), h, complete_1(SV.union{n, ctx, qs, cols}, e2)(hn))
    case SV.QuerySingle{n, ctx, cs, pr, +cols, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_single{cs, pr}}, of) : Met_1(_)
      hn => (cols, complete_1(SV.single{n, ctx, cs, pr, cols}, e)(hn))
    case SV.QueryUnion{n, ctx, qs, all, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_union{qs, all}}, of) : Met_1(_)
      hn => complete_1(SV.union{n, ctx, qs, None{}}, e)(hn)

# --- depth 2: soundness --------------------------------------------------------------------

def clauses_sound_2(cs: List<&2, A.CypherQueryClause>, +ctx: SEM.SCtx, +s: Scope(), +out: Scope(), h: {SEM.sq_clauses(~SEM.sem_sub_2, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clauses{2n, ctx, s, cs, out}>:
  match cs:
    case Nil{}:
      out_eq(z => SV.clauses{2n, ctx, s, Nil{}, z}, s, out, ok_inj(Scope(), s, out, h), SV.ClausesEnd{2n, ctx, s, {==}})
    case +c <> +rest:
      rbind_k(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_2, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_2, rest, ctx, next), out, SV.Rule<SV.clauses{2n, ctx, s, c <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.ClausesMore{2n, ctx, s, c, rest, s1, out, clause_sound(~SEM.sem_sub_2, 2n, hook_sound_2, ctx, s, c, s1, h1), clauses_sound_2(rest, ctx, s1, out, h2), {==}})

def branch_sound_2(q: A.CypherQuery, +ctx: SEM.SCtx, +outer: Scope(), +post: Maybe<&2, Scope()>, h: {SEM.sub_branch(~SEM.sem_sub_2, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}) -> SV.Rule<SV.branch{2n, ctx, outer, q, post}>:
  match q:
    case A.query_single{+cs, None{}}:
      rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_2, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), post, SV.Rule<SV.branch{2n, ctx, outer, A.query_single{cs, None{}}, post}>, h, +s1 => hc => hp =>
        jeq(Maybe<&2, Scope()>, z => SV.branch{2n, ctx, outer, A.query_single{cs, None{}}, z}, None{}, post, ok_inj(Maybe<&2, Scope()>, None{}, post, hp),
          SV.BranchUnit{2n, ctx, outer, cs, s1, clauses_sound_2(cs, ctx, SV.start(cs, outer), s1, hc), {==}}))
    case A.query_single{+cs, Some{+pr}}:
      rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_2, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), post, SV.Rule<SV.branch{2n, ctx, outer, A.query_single{cs, Some{pr}}, post}>, h, +s1 => hc => hp =>
        rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, SV.Rule<SV.branch{2n, ctx, outer, A.query_single{cs, Some{pr}}, post}>, hp, +x => hx => he =>
          jeq(Maybe<&2, Scope()>, z => SV.branch{2n, ctx, outer, A.query_single{cs, Some{pr}}, z}, Some{x}, post, ok_inj(Maybe<&2, Scope()>, Some{x}, post, he),
            SV.BranchReturns{2n, ctx, outer, cs, pr, s1, x, clauses_sound_2(cs, ctx, SV.start(cs, outer), s1, hc), proj_sound(s1, pr, False{}, x, hx), {==}})))
    case A.query_union{qs, all}:
      no_err(Maybe<&2, Scope()>, SV.Rule<SV.branch{2n, ctx, outer, A.query_union{qs, all}, post}>, SEM.serr("InvalidClauseComposition"), post, h)

def branches_sound_2(qs: List<&2, A.CypherQuery>, +ctx: SEM.SCtx, +outer: Scope(), +first: Maybe<&2, Maybe<&2, Scope()>>, +out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_2, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.branches{2n, ctx, outer, qs, first, out}>:
  match qs:
    case Nil{}:
      match first:
        case None{}:
          out_eq(z => SV.branches{2n, ctx, outer, Nil{}, None{}, z}, outer, out, ok_inj(Scope(), outer, out, h), SV.BranchesNone{2n, ctx, outer, {==}})
        case Some{None{}}:
          out_eq(z => SV.branches{2n, ctx, outer, Nil{}, Some{None{}}, z}, outer, out, ok_inj(Scope(), outer, out, h), SV.BranchesUnit{2n, ctx, outer, {==}})
        case Some{Some{+cols}}:
          pick_err_k(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), SEM.serr("VariableAlreadyBound"), R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, out, SV.Rule<SV.branches{2n, ctx, outer, Nil{}, Some{Some{cols}}, out}>, h, hb => ho =>
            out_eq(z => SV.branches{2n, ctx, outer, Nil{}, Some{Some{cols}}, z}, List.append(&2, ST.SVar, cols, outer), out, ok_inj(Scope(), List.append(&2, ST.SVar, cols, outer), out, ho), SV.BranchesJoin{2n, ctx, outer, cols, hb, {==}}))
    case +q <> +rest:
      rbind_k(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_2, ctx, outer, q), +post => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_2, rest, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), out, SV.Rule<SV.branches{2n, ctx, outer, q <> rest, first, out}>, h, +post => hb => h2 =>
        pick_ok_k(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_2, rest, ctx, outer, SEM.sub_keep(first, post)), SEM.serr("DifferentColumnsInUnion"), out, SV.Rule<SV.branches{2n, ctx, outer, q <> rest, first, out}>, h2, ha => h3 =>
          SV.BranchesMore{2n, ctx, outer, q, rest, first, post, out, branch_sound_2(q, ctx, outer, post, hb), ha, branches_sound_2(rest, ctx, outer, SEM.sub_keep(first, post), out, h3), {==}}))

def subq_sound_2(parsed: Maybe<&2, A.CypherQuery>, +ctx: SEM.SCtx, +s: Scope(), tokens: List<&2, T.CypherToken>, +out: Scope(), hp: {SEM.sub_parse(tokens) == parsed : Maybe<&2, A.CypherQuery>}, h: {SEM.sub_check_query(~SEM.sem_sub_2, ctx, s, parsed) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{3n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  match parsed:
    case None{}:
      no_err(Scope(), SV.Rule<SV.clause{3n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>, SEM.serr("InvalidSyntax"), out, h)
    case Some{A.query_single{+cs, +pr}}:
      SV.Subquery{2n, ctx, s, tokens, A.query_single{cs, pr}, out, hp, branches_sound_2([A.query_single{cs, pr}], ctx, s, None{}, out, h), {==}}
    case Some{A.query_union{+qs, +all}}:
      SV.Subquery{2n, ctx, s, tokens, A.query_union{qs, all}, out, hp, branches_sound_2(qs, ctx, s, None{}, out, h), {==}}

def hook_sound_3(ctx: SEM.SCtx, s: Scope(), +tokens: List<&2, T.CypherToken>, out: Scope(), h: {SEM.sem_sub_3(ctx, s, tokens) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{3n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  subq_sound_2(SEM.sub_parse(tokens), ctx, s, tokens, out, {==}, h)

# --- depth 2: completeness ----------------------------------------------------------------------

def Met_2(j: SV.Judgment) -> Type:
  match j:
    case SV.clause{n, ctx, s, c, out}:
      @hn: {n == 2n : Nat} -> {SEM.sq_clause(~SEM.sem_sub_2, ctx, s, c) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.clauses{n, ctx, s, cs, out}:
      @hn: {n == 2n : Nat} -> {SEM.sq_clauses(~SEM.sem_sub_2, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.branch{n, ctx, outer, q, post}:
      @hn: {n == 2n : Nat} -> {SEM.sub_branch(~SEM.sem_sub_2, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}
    case SV.branches{n, ctx, outer, qs, first, out}:
      @hn: {n == 2n : Nat} -> {SEM.sub_branches(~SEM.sem_sub_2, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.single{n, ctx, cs, pr, cols}:
      @hn: {n == 2n : Nat} -> {SEM.sq_single(~SEM.sem_sub_2, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>}
    case SV.union{n, ctx, qs, prev}:
      @hn: {n == 2n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_2, qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case SV.query{n, ctx, q}:
      @hn: {n == 2n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_query(~SEM.sem_sub_2, ctx, q) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case _:
      Unit

def union_step_2(+ctx: SEM.SCtx, +cs: List<&2, A.CypherQueryClause>, +pr: Maybe<&2, A.CypherProjection>, +qs: List<&2, A.CypherQuery>, +prev: Cols(), +cols: Cols(),
  hs: {SEM.sq_single(~SEM.sem_sub_2, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>},
  hc: {SEM.columns_match(prev, cols) == True{} : Bool},
  r: Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_2, qs, ctx, cols) == R.eval_ok{x} : R.CypherEval<Cols()>}>
) -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_2, A.query_single{cs, pr} <> qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>:
  match r:
    case (+x, hx):
      (x, rbind_c(Cols(), Cols(), SEM.sq_branch(~SEM.sem_sub_2, ctx, A.query_single{cs, pr}), +columns => Bool.pick(R.CypherEval<Cols()>, SEM.columns_match(prev, columns), SEM.sq_union(~SEM.sem_sub_2, qs, ctx, columns), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), cols, x, hs,
        pick_c(Cols(), SEM.columns_match(prev, cols), SEM.sq_union(~SEM.sem_sub_2, qs, ctx, cols), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, x, hc, hx)))

def subq_c_2(q: A.CypherQuery, -ctx: SEM.SCtx, -s: Scope(), -out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_2, SV.branches_of(q), ctx, s, None{}) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> {SEM.sub_check_query(~SEM.sem_sub_2, ctx, s, Some{q}) == R.eval_ok{out} : R.CypherEval<Scope()>}:
  match q:
    case A.query_single{cs, pr}:
      h
    case A.query_union{qs, all}:
      h
def complete_2(-j: SV.Judgment, d: SV.Rule<j>) -> Met_2(j):
  match d:
    case SV.BindEnd{s, m, l, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, Nil{}, l, s}, of) : Met_2(_)
      Unit{}
    case SV.NodeNew{s, m, x, d, one, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_2(_)
      Unit{}
    case SV.NodeMatched{s, x, d, one, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_2(_)
      Unit{}
    case SV.NodeLinked{s, x, d, one, t, rest, l, out, h, hd, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_2(_)
      Unit{}
    case SV.RelNew{s, m, x, v, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_rel{x, v} <> rest, l, out}, of) : Met_2(_)
      Unit{}
    case SV.RelMatched{s, x, t, rest, l, out, h, hl, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out}, of) : Met_2(_)
      Unit{}
    case SV.RelsMatched{s, x, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, True{}} <> rest, l, out}, of) : Met_2(_)
      Unit{}
    case SV.PathNew{s, m, x, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_path{x} <> rest, l, out}, of) : Met_2(_)
      Unit{}
    case SV.DeleteEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, Nil{}}, of) : Met_2(_)
      Unit{}
    case SV.DeleteOne{s, e, es, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, e <> es}, of) : Met_2(_)
      Unit{}
    case SV.ColumnsEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, Nil{}, Nil{}}, of) : Met_2(_)
      Unit{}
    case SV.ColumnStar{s, item, rest, cols, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, cols}, of) : Met_2(_)
      Unit{}
    case SV.ColumnOf{s, item, rest, t, cols, h, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, ST.svar{SEM.item_column(item), t} <> cols}, of) : Met_2(_)
      Unit{}
    case SV.OrdersEnd{s, pairs, keys, g, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, Nil{}}, of) : Met_2(_)
      Unit{}
    case SV.OrderOne{s, pairs, keys, g, e, es, t, h1, e1, h2, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, e <> es}, of) : Met_2(_)
      Unit{}
    case SV.Project{s, distinct, items, where_expr, order, skip, limit, is_with, cols, h0, e1, h1, e2, h2, h3, e3, h4, h5, of}:
      %Equal.sym(SV.Judgment, j, SV.projection{s, A.cypher_projection{distinct, items, where_expr, order, skip, limit}, is_with, SV.after(SEM.items_have_star(items), s, cols)}, of) : Met_2(_)
      Unit{}
    case SV.ArgsEnd{s, types, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, Nil{}, types}, of) : Met_2(_)
      Unit{}
    case SV.ArgUndeclared{s, e, es, t, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, Nil{}}, of) : Met_2(_)
      Unit{}
    case SV.ArgDeclared{s, e, es, d, ds, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, d <> ds}, of) : Met_2(_)
      Unit{}
    case SV.Implicit{params, s, ins, types, es, hi, h, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_2(_)
      Unit{}
    case SV.Explicit{params, s, ins, types, es, hi, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_2(_)
      Unit{}
    case SV.Match{n, ctx, +s, optional, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_match{optional, p, w}}, out}, of) : Met_2(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.MandatoryMatch{n, ctx, +s, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_mandatory_match{p, w}}, out}, of) : Met_2(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.Unwind{n, ctx, +s, +e, +x, +t, e1, h, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, ST.svar{x, ST.st_elem(t)} <> s}, of) : Met_2(_)
      hn => rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, e), t2 => Bool.pick(R.CypherEval<Scope()>, SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t2)} <> s}), t, ST.svar{x, ST.st_elem(t)} <> s, SL.check_complete(e, s, ST.sagg_forbidden{}, t, e1), pick_cf(Scope(), SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t)} <> s}, ST.svar{x, ST.st_elem(t)} <> s, none_has(x, s, h), {==}))
    case SV.With{n, ctx, s, pr, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_with{pr}}, out}, of) : Met_2(_)
      hn => complete1(SV.projection{s, pr, True{}, out}, e)
    case SV.CallProc{n, +params, +procs, +standalone, +s, +ns, +name, +es, +yields, +w, +p, hm, hy, hf, ho, hk, e1, hb, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, SEM.names_svars(SV.yielded(yields, p), s)}, of) : Met_2(_)
      hn => pick_c(Scope(), Bool.or(standalone, Bool.not(SV.implicit(es))), Bool.pick(R.CypherEval<Scope()>, Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}), R.eval_error{SEM.serr("InvalidArgumentPassingMode")}, SEM.names_svars(SV.yielded(yields, p), s), hm, pick_c(Scope(), Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}, SEM.names_svars(SV.yielded(yields, p), s), hy, at_c(Maybe<&2, PE.CypherProcedure>, Scope(), z => SEM.sc_call_found(standalone, z, params, s, es, yields, w), PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), Some{p}, SEM.names_svars(SV.yielded(yields, p), s), hf, pick_cf(Scope(), Bool.and(Bool.and(Bool.not(standalone), SEM.yields_none(yields)), Bool.not(SEM.yields_none_outputs(SV.outputs(p)))), R.eval_error{SEM.serr("UndefinedVariable")}, Bool.pick(R.CypherEval<Scope()>, SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}), SEM.names_svars(SV.yielded(yields, p), s), ho, pick_c(Scope(), SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}, SEM.names_svars(SV.yielded(yields, p), s), hk, rbind_c(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w), ST.st_any{}, SEM.names_svars(SV.yielded(yields, p), s), complete1(SV.arguments{params, s, SV.inputs(p), SV.input_types(p), es}, e1), pick_cf(Scope(), SV.rebinds(SV.yielded(yields, p), s), R.eval_error{SEM.serr("VariableAlreadyBound")}, SEM.after_type(SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), SEM.names_svars(SV.yielded(yields, p), s)), SEM.names_svars(SV.yielded(yields, p), s), hb, rbind_c(ST.SType, Scope(), SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), t2 => R.eval_ok{SEM.names_svars(SV.yielded(yields, p), s)}, ST.st_bool{}, SEM.names_svars(SV.yielded(yields, p), s), where_complete(SEM.names_svars(SV.yielded(yields, p), s), w, e2), {==}))))))))
    case SV.Subquery{m, +ctx, +s, tokens, +q, +out, hp, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{1n+m, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}, of) : Met_2(_)
      hn => at_c(Maybe<&2, A.CypherQuery>, Scope(), z => SEM.sub_check_query(~SEM.sem_sub_1, ctx, s, z), SEM.sub_parse(tokens), Some{q}, out, hp, subq_c_1(q, ctx, s, out, complete_1(SV.branches{m, ctx, s, SV.branches_of(q), None{}, out}, e)(succ_inj(m, 1n, hn))))
    case SV.Create{s, p, out, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_create{p}, out}, of) : Met_2(_)
      Unit{}
    case SV.Merge{s, p, actions, out, t, u, e1, h, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_merge{p, actions}, out}, of) : Met_2(_)
      Unit{}
    case SV.Set{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_set{items}, s}, of) : Met_2(_)
      Unit{}
    case SV.Remove{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_remove{items}, s}, of) : Met_2(_)
      Unit{}
    case SV.Delete{s, detach, es, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_delete{detach, es}, s}, of) : Met_2(_)
      Unit{}
    case SV.Foreach{s, x, e, us, t, inner, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_foreach{x, e, us}, s}, of) : Met_2(_)
      Unit{}
    case SV.UpdatesEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, Nil{}, s}, of) : Met_2(_)
      Unit{}
    case SV.UpdatesMore{s, u, us, s1, out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, u <> us, out}, of) : Met_2(_)
      Unit{}
    case SV.Updating{n, ctx, s, u, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_updating{u}, out}, of) : Met_2(_)
      hn => complete1(SV.updates{s, [u], out}, e)
    case SV.ClausesEnd{n, ctx, s, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, Nil{}, s}, of) : Met_2(_)
      hn => {==}
    case SV.ClausesMore{n, +ctx, +s, +c, +cs, +s1, +out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, c <> cs, out}, of) : Met_2(_)
      +hn => rbind_c(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_2, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_2, cs, ctx, next), s1, out, complete_2(SV.clause{n, ctx, s, c, s1}, e1)(hn), complete_2(SV.clauses{n, ctx, s1, cs, out}, e2)(hn))
    case SV.BranchUnit{n, +ctx, +outer, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, None{}}, None{}}, of) : Met_2(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_2, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), s1, None{}, complete_2(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e)(hn), {==})
    case SV.BranchReturns{n, +ctx, +outer, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, Some{pr}}, Some{post}}, of) : Met_2(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_2, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), s1, Some{post}, complete_2(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e1)(hn), rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, Some{post}, complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.BranchesNone{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, None{}, outer}, of) : Met_2(_)
      hn => {==}
    case SV.BranchesUnit{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{None{}}, outer}, of) : Met_2(_)
      hn => {==}
    case SV.BranchesJoin{n, ctx, +outer, +cols, h, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{Some{cols}}, List.append(&2, ST.SVar, cols, outer)}, of) : Met_2(_)
      hn => pick_cf(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, List.append(&2, ST.SVar, cols, outer), h, {==})
    case SV.BranchesMore{n, +ctx, +outer, +q, +qs, +first, +post, +out, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, q <> qs, first, out}, of) : Met_2(_)
      +hn => rbind_c(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_2, ctx, outer, q), +post2 => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post2), SEM.sub_branches(~SEM.sem_sub_2, qs, ctx, outer, SEM.sub_keep(first, post2)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), post, out, complete_2(SV.branch{n, ctx, outer, q, post}, e1)(hn), pick_c(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_2, qs, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, out, h, complete_2(SV.branches{n, ctx, outer, qs, SEM.sub_keep(first, post), out}, e2)(hn)))
    case SV.Single{n, +ctx, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, None{}, None{}}, of) : Met_2(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_2, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, None{}), s1, None{}, complete_2(SV.clauses{n, ctx, Nil{}, cs, s1}, e)(hn), {==})
    case SV.SingleReturns{n, +ctx, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, Some{pr}, SV.columns_of(SEM.projection_has_star(pr), post)}, of) : Met_2(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_2, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, Some{pr}), s1, SV.columns_of(SEM.projection_has_star(pr), post), complete_2(SV.clauses{n, ctx, Nil{}, cs, s1}, e1)(hn), rbind_c(Scope(), Cols(), SEM.sproj(s1, pr, False{}), post2 => R.eval_ok{Bool.pick(Cols(), SEM.projection_has_star(pr), None{}, Some{SEM.scope_names(post2)})}, post, SV.columns_of(SEM.projection_has_star(pr), post), complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.UnionEnd{n, ctx, prev, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, Nil{}, prev}, of) : Met_2(_)
      hn => (prev, {==})
    case SV.UnionMore{n, +ctx, +cs, +pr, +qs, prev, +cols, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, A.query_single{cs, pr} <> qs, prev}, of) : Met_2(_)
      +hn => union_step_2(ctx, cs, pr, qs, prev, cols, complete_2(SV.single{n, ctx, cs, pr, cols}, e1)(hn), h, complete_2(SV.union{n, ctx, qs, cols}, e2)(hn))
    case SV.QuerySingle{n, ctx, cs, pr, +cols, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_single{cs, pr}}, of) : Met_2(_)
      hn => (cols, complete_2(SV.single{n, ctx, cs, pr, cols}, e)(hn))
    case SV.QueryUnion{n, ctx, qs, all, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_union{qs, all}}, of) : Met_2(_)
      hn => complete_2(SV.union{n, ctx, qs, None{}}, e)(hn)

# --- depth 3: soundness --------------------------------------------------------------------

def clauses_sound_3(cs: List<&2, A.CypherQueryClause>, +ctx: SEM.SCtx, +s: Scope(), +out: Scope(), h: {SEM.sq_clauses(~SEM.sem_sub_3, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clauses{3n, ctx, s, cs, out}>:
  match cs:
    case Nil{}:
      out_eq(z => SV.clauses{3n, ctx, s, Nil{}, z}, s, out, ok_inj(Scope(), s, out, h), SV.ClausesEnd{3n, ctx, s, {==}})
    case +c <> +rest:
      rbind_k(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_3, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_3, rest, ctx, next), out, SV.Rule<SV.clauses{3n, ctx, s, c <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.ClausesMore{3n, ctx, s, c, rest, s1, out, clause_sound(~SEM.sem_sub_3, 3n, hook_sound_3, ctx, s, c, s1, h1), clauses_sound_3(rest, ctx, s1, out, h2), {==}})

def branch_sound_3(q: A.CypherQuery, +ctx: SEM.SCtx, +outer: Scope(), +post: Maybe<&2, Scope()>, h: {SEM.sub_branch(~SEM.sem_sub_3, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}) -> SV.Rule<SV.branch{3n, ctx, outer, q, post}>:
  match q:
    case A.query_single{+cs, None{}}:
      rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_3, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), post, SV.Rule<SV.branch{3n, ctx, outer, A.query_single{cs, None{}}, post}>, h, +s1 => hc => hp =>
        jeq(Maybe<&2, Scope()>, z => SV.branch{3n, ctx, outer, A.query_single{cs, None{}}, z}, None{}, post, ok_inj(Maybe<&2, Scope()>, None{}, post, hp),
          SV.BranchUnit{3n, ctx, outer, cs, s1, clauses_sound_3(cs, ctx, SV.start(cs, outer), s1, hc), {==}}))
    case A.query_single{+cs, Some{+pr}}:
      rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_3, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), post, SV.Rule<SV.branch{3n, ctx, outer, A.query_single{cs, Some{pr}}, post}>, h, +s1 => hc => hp =>
        rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, SV.Rule<SV.branch{3n, ctx, outer, A.query_single{cs, Some{pr}}, post}>, hp, +x => hx => he =>
          jeq(Maybe<&2, Scope()>, z => SV.branch{3n, ctx, outer, A.query_single{cs, Some{pr}}, z}, Some{x}, post, ok_inj(Maybe<&2, Scope()>, Some{x}, post, he),
            SV.BranchReturns{3n, ctx, outer, cs, pr, s1, x, clauses_sound_3(cs, ctx, SV.start(cs, outer), s1, hc), proj_sound(s1, pr, False{}, x, hx), {==}})))
    case A.query_union{qs, all}:
      no_err(Maybe<&2, Scope()>, SV.Rule<SV.branch{3n, ctx, outer, A.query_union{qs, all}, post}>, SEM.serr("InvalidClauseComposition"), post, h)

def branches_sound_3(qs: List<&2, A.CypherQuery>, +ctx: SEM.SCtx, +outer: Scope(), +first: Maybe<&2, Maybe<&2, Scope()>>, +out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_3, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.branches{3n, ctx, outer, qs, first, out}>:
  match qs:
    case Nil{}:
      match first:
        case None{}:
          out_eq(z => SV.branches{3n, ctx, outer, Nil{}, None{}, z}, outer, out, ok_inj(Scope(), outer, out, h), SV.BranchesNone{3n, ctx, outer, {==}})
        case Some{None{}}:
          out_eq(z => SV.branches{3n, ctx, outer, Nil{}, Some{None{}}, z}, outer, out, ok_inj(Scope(), outer, out, h), SV.BranchesUnit{3n, ctx, outer, {==}})
        case Some{Some{+cols}}:
          pick_err_k(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), SEM.serr("VariableAlreadyBound"), R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, out, SV.Rule<SV.branches{3n, ctx, outer, Nil{}, Some{Some{cols}}, out}>, h, hb => ho =>
            out_eq(z => SV.branches{3n, ctx, outer, Nil{}, Some{Some{cols}}, z}, List.append(&2, ST.SVar, cols, outer), out, ok_inj(Scope(), List.append(&2, ST.SVar, cols, outer), out, ho), SV.BranchesJoin{3n, ctx, outer, cols, hb, {==}}))
    case +q <> +rest:
      rbind_k(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_3, ctx, outer, q), +post => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_3, rest, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), out, SV.Rule<SV.branches{3n, ctx, outer, q <> rest, first, out}>, h, +post => hb => h2 =>
        pick_ok_k(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_3, rest, ctx, outer, SEM.sub_keep(first, post)), SEM.serr("DifferentColumnsInUnion"), out, SV.Rule<SV.branches{3n, ctx, outer, q <> rest, first, out}>, h2, ha => h3 =>
          SV.BranchesMore{3n, ctx, outer, q, rest, first, post, out, branch_sound_3(q, ctx, outer, post, hb), ha, branches_sound_3(rest, ctx, outer, SEM.sub_keep(first, post), out, h3), {==}}))

def subq_sound_3(parsed: Maybe<&2, A.CypherQuery>, +ctx: SEM.SCtx, +s: Scope(), tokens: List<&2, T.CypherToken>, +out: Scope(), hp: {SEM.sub_parse(tokens) == parsed : Maybe<&2, A.CypherQuery>}, h: {SEM.sub_check_query(~SEM.sem_sub_3, ctx, s, parsed) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{4n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  match parsed:
    case None{}:
      no_err(Scope(), SV.Rule<SV.clause{4n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>, SEM.serr("InvalidSyntax"), out, h)
    case Some{A.query_single{+cs, +pr}}:
      SV.Subquery{3n, ctx, s, tokens, A.query_single{cs, pr}, out, hp, branches_sound_3([A.query_single{cs, pr}], ctx, s, None{}, out, h), {==}}
    case Some{A.query_union{+qs, +all}}:
      SV.Subquery{3n, ctx, s, tokens, A.query_union{qs, all}, out, hp, branches_sound_3(qs, ctx, s, None{}, out, h), {==}}

def hook_sound_4(ctx: SEM.SCtx, s: Scope(), +tokens: List<&2, T.CypherToken>, out: Scope(), h: {SEM.sem_sub_4(ctx, s, tokens) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{4n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  subq_sound_3(SEM.sub_parse(tokens), ctx, s, tokens, out, {==}, h)

# --- depth 3: completeness ----------------------------------------------------------------------

def Met_3(j: SV.Judgment) -> Type:
  match j:
    case SV.clause{n, ctx, s, c, out}:
      @hn: {n == 3n : Nat} -> {SEM.sq_clause(~SEM.sem_sub_3, ctx, s, c) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.clauses{n, ctx, s, cs, out}:
      @hn: {n == 3n : Nat} -> {SEM.sq_clauses(~SEM.sem_sub_3, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.branch{n, ctx, outer, q, post}:
      @hn: {n == 3n : Nat} -> {SEM.sub_branch(~SEM.sem_sub_3, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}
    case SV.branches{n, ctx, outer, qs, first, out}:
      @hn: {n == 3n : Nat} -> {SEM.sub_branches(~SEM.sem_sub_3, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.single{n, ctx, cs, pr, cols}:
      @hn: {n == 3n : Nat} -> {SEM.sq_single(~SEM.sem_sub_3, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>}
    case SV.union{n, ctx, qs, prev}:
      @hn: {n == 3n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_3, qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case SV.query{n, ctx, q}:
      @hn: {n == 3n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_query(~SEM.sem_sub_3, ctx, q) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case _:
      Unit

def union_step_3(+ctx: SEM.SCtx, +cs: List<&2, A.CypherQueryClause>, +pr: Maybe<&2, A.CypherProjection>, +qs: List<&2, A.CypherQuery>, +prev: Cols(), +cols: Cols(),
  hs: {SEM.sq_single(~SEM.sem_sub_3, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>},
  hc: {SEM.columns_match(prev, cols) == True{} : Bool},
  r: Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_3, qs, ctx, cols) == R.eval_ok{x} : R.CypherEval<Cols()>}>
) -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_3, A.query_single{cs, pr} <> qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>:
  match r:
    case (+x, hx):
      (x, rbind_c(Cols(), Cols(), SEM.sq_branch(~SEM.sem_sub_3, ctx, A.query_single{cs, pr}), +columns => Bool.pick(R.CypherEval<Cols()>, SEM.columns_match(prev, columns), SEM.sq_union(~SEM.sem_sub_3, qs, ctx, columns), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), cols, x, hs,
        pick_c(Cols(), SEM.columns_match(prev, cols), SEM.sq_union(~SEM.sem_sub_3, qs, ctx, cols), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, x, hc, hx)))

def subq_c_3(q: A.CypherQuery, -ctx: SEM.SCtx, -s: Scope(), -out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_3, SV.branches_of(q), ctx, s, None{}) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> {SEM.sub_check_query(~SEM.sem_sub_3, ctx, s, Some{q}) == R.eval_ok{out} : R.CypherEval<Scope()>}:
  match q:
    case A.query_single{cs, pr}:
      h
    case A.query_union{qs, all}:
      h
def complete_3(-j: SV.Judgment, d: SV.Rule<j>) -> Met_3(j):
  match d:
    case SV.BindEnd{s, m, l, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, Nil{}, l, s}, of) : Met_3(_)
      Unit{}
    case SV.NodeNew{s, m, x, d, one, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_3(_)
      Unit{}
    case SV.NodeMatched{s, x, d, one, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_3(_)
      Unit{}
    case SV.NodeLinked{s, x, d, one, t, rest, l, out, h, hd, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_3(_)
      Unit{}
    case SV.RelNew{s, m, x, v, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_rel{x, v} <> rest, l, out}, of) : Met_3(_)
      Unit{}
    case SV.RelMatched{s, x, t, rest, l, out, h, hl, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out}, of) : Met_3(_)
      Unit{}
    case SV.RelsMatched{s, x, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, True{}} <> rest, l, out}, of) : Met_3(_)
      Unit{}
    case SV.PathNew{s, m, x, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_path{x} <> rest, l, out}, of) : Met_3(_)
      Unit{}
    case SV.DeleteEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, Nil{}}, of) : Met_3(_)
      Unit{}
    case SV.DeleteOne{s, e, es, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, e <> es}, of) : Met_3(_)
      Unit{}
    case SV.ColumnsEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, Nil{}, Nil{}}, of) : Met_3(_)
      Unit{}
    case SV.ColumnStar{s, item, rest, cols, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, cols}, of) : Met_3(_)
      Unit{}
    case SV.ColumnOf{s, item, rest, t, cols, h, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, ST.svar{SEM.item_column(item), t} <> cols}, of) : Met_3(_)
      Unit{}
    case SV.OrdersEnd{s, pairs, keys, g, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, Nil{}}, of) : Met_3(_)
      Unit{}
    case SV.OrderOne{s, pairs, keys, g, e, es, t, h1, e1, h2, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, e <> es}, of) : Met_3(_)
      Unit{}
    case SV.Project{s, distinct, items, where_expr, order, skip, limit, is_with, cols, h0, e1, h1, e2, h2, h3, e3, h4, h5, of}:
      %Equal.sym(SV.Judgment, j, SV.projection{s, A.cypher_projection{distinct, items, where_expr, order, skip, limit}, is_with, SV.after(SEM.items_have_star(items), s, cols)}, of) : Met_3(_)
      Unit{}
    case SV.ArgsEnd{s, types, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, Nil{}, types}, of) : Met_3(_)
      Unit{}
    case SV.ArgUndeclared{s, e, es, t, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, Nil{}}, of) : Met_3(_)
      Unit{}
    case SV.ArgDeclared{s, e, es, d, ds, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, d <> ds}, of) : Met_3(_)
      Unit{}
    case SV.Implicit{params, s, ins, types, es, hi, h, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_3(_)
      Unit{}
    case SV.Explicit{params, s, ins, types, es, hi, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_3(_)
      Unit{}
    case SV.Match{n, ctx, +s, optional, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_match{optional, p, w}}, out}, of) : Met_3(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.MandatoryMatch{n, ctx, +s, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_mandatory_match{p, w}}, out}, of) : Met_3(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.Unwind{n, ctx, +s, +e, +x, +t, e1, h, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, ST.svar{x, ST.st_elem(t)} <> s}, of) : Met_3(_)
      hn => rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, e), t2 => Bool.pick(R.CypherEval<Scope()>, SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t2)} <> s}), t, ST.svar{x, ST.st_elem(t)} <> s, SL.check_complete(e, s, ST.sagg_forbidden{}, t, e1), pick_cf(Scope(), SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t)} <> s}, ST.svar{x, ST.st_elem(t)} <> s, none_has(x, s, h), {==}))
    case SV.With{n, ctx, s, pr, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_with{pr}}, out}, of) : Met_3(_)
      hn => complete1(SV.projection{s, pr, True{}, out}, e)
    case SV.CallProc{n, +params, +procs, +standalone, +s, +ns, +name, +es, +yields, +w, +p, hm, hy, hf, ho, hk, e1, hb, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, SEM.names_svars(SV.yielded(yields, p), s)}, of) : Met_3(_)
      hn => pick_c(Scope(), Bool.or(standalone, Bool.not(SV.implicit(es))), Bool.pick(R.CypherEval<Scope()>, Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}), R.eval_error{SEM.serr("InvalidArgumentPassingMode")}, SEM.names_svars(SV.yielded(yields, p), s), hm, pick_c(Scope(), Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}, SEM.names_svars(SV.yielded(yields, p), s), hy, at_c(Maybe<&2, PE.CypherProcedure>, Scope(), z => SEM.sc_call_found(standalone, z, params, s, es, yields, w), PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), Some{p}, SEM.names_svars(SV.yielded(yields, p), s), hf, pick_cf(Scope(), Bool.and(Bool.and(Bool.not(standalone), SEM.yields_none(yields)), Bool.not(SEM.yields_none_outputs(SV.outputs(p)))), R.eval_error{SEM.serr("UndefinedVariable")}, Bool.pick(R.CypherEval<Scope()>, SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}), SEM.names_svars(SV.yielded(yields, p), s), ho, pick_c(Scope(), SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}, SEM.names_svars(SV.yielded(yields, p), s), hk, rbind_c(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w), ST.st_any{}, SEM.names_svars(SV.yielded(yields, p), s), complete1(SV.arguments{params, s, SV.inputs(p), SV.input_types(p), es}, e1), pick_cf(Scope(), SV.rebinds(SV.yielded(yields, p), s), R.eval_error{SEM.serr("VariableAlreadyBound")}, SEM.after_type(SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), SEM.names_svars(SV.yielded(yields, p), s)), SEM.names_svars(SV.yielded(yields, p), s), hb, rbind_c(ST.SType, Scope(), SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), t2 => R.eval_ok{SEM.names_svars(SV.yielded(yields, p), s)}, ST.st_bool{}, SEM.names_svars(SV.yielded(yields, p), s), where_complete(SEM.names_svars(SV.yielded(yields, p), s), w, e2), {==}))))))))
    case SV.Subquery{m, +ctx, +s, tokens, +q, +out, hp, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{1n+m, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}, of) : Met_3(_)
      hn => at_c(Maybe<&2, A.CypherQuery>, Scope(), z => SEM.sub_check_query(~SEM.sem_sub_2, ctx, s, z), SEM.sub_parse(tokens), Some{q}, out, hp, subq_c_2(q, ctx, s, out, complete_2(SV.branches{m, ctx, s, SV.branches_of(q), None{}, out}, e)(succ_inj(m, 2n, hn))))
    case SV.Create{s, p, out, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_create{p}, out}, of) : Met_3(_)
      Unit{}
    case SV.Merge{s, p, actions, out, t, u, e1, h, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_merge{p, actions}, out}, of) : Met_3(_)
      Unit{}
    case SV.Set{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_set{items}, s}, of) : Met_3(_)
      Unit{}
    case SV.Remove{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_remove{items}, s}, of) : Met_3(_)
      Unit{}
    case SV.Delete{s, detach, es, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_delete{detach, es}, s}, of) : Met_3(_)
      Unit{}
    case SV.Foreach{s, x, e, us, t, inner, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_foreach{x, e, us}, s}, of) : Met_3(_)
      Unit{}
    case SV.UpdatesEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, Nil{}, s}, of) : Met_3(_)
      Unit{}
    case SV.UpdatesMore{s, u, us, s1, out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, u <> us, out}, of) : Met_3(_)
      Unit{}
    case SV.Updating{n, ctx, s, u, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_updating{u}, out}, of) : Met_3(_)
      hn => complete1(SV.updates{s, [u], out}, e)
    case SV.ClausesEnd{n, ctx, s, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, Nil{}, s}, of) : Met_3(_)
      hn => {==}
    case SV.ClausesMore{n, +ctx, +s, +c, +cs, +s1, +out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, c <> cs, out}, of) : Met_3(_)
      +hn => rbind_c(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_3, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_3, cs, ctx, next), s1, out, complete_3(SV.clause{n, ctx, s, c, s1}, e1)(hn), complete_3(SV.clauses{n, ctx, s1, cs, out}, e2)(hn))
    case SV.BranchUnit{n, +ctx, +outer, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, None{}}, None{}}, of) : Met_3(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_3, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), s1, None{}, complete_3(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e)(hn), {==})
    case SV.BranchReturns{n, +ctx, +outer, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, Some{pr}}, Some{post}}, of) : Met_3(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_3, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), s1, Some{post}, complete_3(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e1)(hn), rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, Some{post}, complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.BranchesNone{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, None{}, outer}, of) : Met_3(_)
      hn => {==}
    case SV.BranchesUnit{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{None{}}, outer}, of) : Met_3(_)
      hn => {==}
    case SV.BranchesJoin{n, ctx, +outer, +cols, h, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{Some{cols}}, List.append(&2, ST.SVar, cols, outer)}, of) : Met_3(_)
      hn => pick_cf(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, List.append(&2, ST.SVar, cols, outer), h, {==})
    case SV.BranchesMore{n, +ctx, +outer, +q, +qs, +first, +post, +out, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, q <> qs, first, out}, of) : Met_3(_)
      +hn => rbind_c(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_3, ctx, outer, q), +post2 => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post2), SEM.sub_branches(~SEM.sem_sub_3, qs, ctx, outer, SEM.sub_keep(first, post2)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), post, out, complete_3(SV.branch{n, ctx, outer, q, post}, e1)(hn), pick_c(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_3, qs, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, out, h, complete_3(SV.branches{n, ctx, outer, qs, SEM.sub_keep(first, post), out}, e2)(hn)))
    case SV.Single{n, +ctx, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, None{}, None{}}, of) : Met_3(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_3, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, None{}), s1, None{}, complete_3(SV.clauses{n, ctx, Nil{}, cs, s1}, e)(hn), {==})
    case SV.SingleReturns{n, +ctx, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, Some{pr}, SV.columns_of(SEM.projection_has_star(pr), post)}, of) : Met_3(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_3, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, Some{pr}), s1, SV.columns_of(SEM.projection_has_star(pr), post), complete_3(SV.clauses{n, ctx, Nil{}, cs, s1}, e1)(hn), rbind_c(Scope(), Cols(), SEM.sproj(s1, pr, False{}), post2 => R.eval_ok{Bool.pick(Cols(), SEM.projection_has_star(pr), None{}, Some{SEM.scope_names(post2)})}, post, SV.columns_of(SEM.projection_has_star(pr), post), complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.UnionEnd{n, ctx, prev, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, Nil{}, prev}, of) : Met_3(_)
      hn => (prev, {==})
    case SV.UnionMore{n, +ctx, +cs, +pr, +qs, prev, +cols, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, A.query_single{cs, pr} <> qs, prev}, of) : Met_3(_)
      +hn => union_step_3(ctx, cs, pr, qs, prev, cols, complete_3(SV.single{n, ctx, cs, pr, cols}, e1)(hn), h, complete_3(SV.union{n, ctx, qs, cols}, e2)(hn))
    case SV.QuerySingle{n, ctx, cs, pr, +cols, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_single{cs, pr}}, of) : Met_3(_)
      hn => (cols, complete_3(SV.single{n, ctx, cs, pr, cols}, e)(hn))
    case SV.QueryUnion{n, ctx, qs, all, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_union{qs, all}}, of) : Met_3(_)
      hn => complete_3(SV.union{n, ctx, qs, None{}}, e)(hn)

# --- depth 4: soundness --------------------------------------------------------------------

def clauses_sound_4(cs: List<&2, A.CypherQueryClause>, +ctx: SEM.SCtx, +s: Scope(), +out: Scope(), h: {SEM.sq_clauses(~SEM.sem_sub_4, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clauses{4n, ctx, s, cs, out}>:
  match cs:
    case Nil{}:
      out_eq(z => SV.clauses{4n, ctx, s, Nil{}, z}, s, out, ok_inj(Scope(), s, out, h), SV.ClausesEnd{4n, ctx, s, {==}})
    case +c <> +rest:
      rbind_k(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_4, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_4, rest, ctx, next), out, SV.Rule<SV.clauses{4n, ctx, s, c <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.ClausesMore{4n, ctx, s, c, rest, s1, out, clause_sound(~SEM.sem_sub_4, 4n, hook_sound_4, ctx, s, c, s1, h1), clauses_sound_4(rest, ctx, s1, out, h2), {==}})

def branch_sound_4(q: A.CypherQuery, +ctx: SEM.SCtx, +outer: Scope(), +post: Maybe<&2, Scope()>, h: {SEM.sub_branch(~SEM.sem_sub_4, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}) -> SV.Rule<SV.branch{4n, ctx, outer, q, post}>:
  match q:
    case A.query_single{+cs, None{}}:
      rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_4, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), post, SV.Rule<SV.branch{4n, ctx, outer, A.query_single{cs, None{}}, post}>, h, +s1 => hc => hp =>
        jeq(Maybe<&2, Scope()>, z => SV.branch{4n, ctx, outer, A.query_single{cs, None{}}, z}, None{}, post, ok_inj(Maybe<&2, Scope()>, None{}, post, hp),
          SV.BranchUnit{4n, ctx, outer, cs, s1, clauses_sound_4(cs, ctx, SV.start(cs, outer), s1, hc), {==}}))
    case A.query_single{+cs, Some{+pr}}:
      rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_4, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), post, SV.Rule<SV.branch{4n, ctx, outer, A.query_single{cs, Some{pr}}, post}>, h, +s1 => hc => hp =>
        rbind_k(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, SV.Rule<SV.branch{4n, ctx, outer, A.query_single{cs, Some{pr}}, post}>, hp, +x => hx => he =>
          jeq(Maybe<&2, Scope()>, z => SV.branch{4n, ctx, outer, A.query_single{cs, Some{pr}}, z}, Some{x}, post, ok_inj(Maybe<&2, Scope()>, Some{x}, post, he),
            SV.BranchReturns{4n, ctx, outer, cs, pr, s1, x, clauses_sound_4(cs, ctx, SV.start(cs, outer), s1, hc), proj_sound(s1, pr, False{}, x, hx), {==}})))
    case A.query_union{qs, all}:
      no_err(Maybe<&2, Scope()>, SV.Rule<SV.branch{4n, ctx, outer, A.query_union{qs, all}, post}>, SEM.serr("InvalidClauseComposition"), post, h)

def branches_sound_4(qs: List<&2, A.CypherQuery>, +ctx: SEM.SCtx, +outer: Scope(), +first: Maybe<&2, Maybe<&2, Scope()>>, +out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_4, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.branches{4n, ctx, outer, qs, first, out}>:
  match qs:
    case Nil{}:
      match first:
        case None{}:
          out_eq(z => SV.branches{4n, ctx, outer, Nil{}, None{}, z}, outer, out, ok_inj(Scope(), outer, out, h), SV.BranchesNone{4n, ctx, outer, {==}})
        case Some{None{}}:
          out_eq(z => SV.branches{4n, ctx, outer, Nil{}, Some{None{}}, z}, outer, out, ok_inj(Scope(), outer, out, h), SV.BranchesUnit{4n, ctx, outer, {==}})
        case Some{Some{+cols}}:
          pick_err_k(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), SEM.serr("VariableAlreadyBound"), R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, out, SV.Rule<SV.branches{4n, ctx, outer, Nil{}, Some{Some{cols}}, out}>, h, hb => ho =>
            out_eq(z => SV.branches{4n, ctx, outer, Nil{}, Some{Some{cols}}, z}, List.append(&2, ST.SVar, cols, outer), out, ok_inj(Scope(), List.append(&2, ST.SVar, cols, outer), out, ho), SV.BranchesJoin{4n, ctx, outer, cols, hb, {==}}))
    case +q <> +rest:
      rbind_k(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_4, ctx, outer, q), +post => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_4, rest, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), out, SV.Rule<SV.branches{4n, ctx, outer, q <> rest, first, out}>, h, +post => hb => h2 =>
        pick_ok_k(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_4, rest, ctx, outer, SEM.sub_keep(first, post)), SEM.serr("DifferentColumnsInUnion"), out, SV.Rule<SV.branches{4n, ctx, outer, q <> rest, first, out}>, h2, ha => h3 =>
          SV.BranchesMore{4n, ctx, outer, q, rest, first, post, out, branch_sound_4(q, ctx, outer, post, hb), ha, branches_sound_4(rest, ctx, outer, SEM.sub_keep(first, post), out, h3), {==}}))

def subq_sound_4(parsed: Maybe<&2, A.CypherQuery>, +ctx: SEM.SCtx, +s: Scope(), tokens: List<&2, T.CypherToken>, +out: Scope(), hp: {SEM.sub_parse(tokens) == parsed : Maybe<&2, A.CypherQuery>}, h: {SEM.sub_check_query(~SEM.sem_sub_4, ctx, s, parsed) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{5n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  match parsed:
    case None{}:
      no_err(Scope(), SV.Rule<SV.clause{5n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>, SEM.serr("InvalidSyntax"), out, h)
    case Some{A.query_single{+cs, +pr}}:
      SV.Subquery{4n, ctx, s, tokens, A.query_single{cs, pr}, out, hp, branches_sound_4([A.query_single{cs, pr}], ctx, s, None{}, out, h), {==}}
    case Some{A.query_union{+qs, +all}}:
      SV.Subquery{4n, ctx, s, tokens, A.query_union{qs, all}, out, hp, branches_sound_4(qs, ctx, s, None{}, out, h), {==}}

def hook_sound_5(ctx: SEM.SCtx, s: Scope(), +tokens: List<&2, T.CypherToken>, out: Scope(), h: {SEM.sem_sub_5(ctx, s, tokens) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clause{5n, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}>:
  subq_sound_4(SEM.sub_parse(tokens), ctx, s, tokens, out, {==}, h)

# --- depth 4: completeness ----------------------------------------------------------------------

def Met_4(j: SV.Judgment) -> Type:
  match j:
    case SV.clause{n, ctx, s, c, out}:
      @hn: {n == 4n : Nat} -> {SEM.sq_clause(~SEM.sem_sub_4, ctx, s, c) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.clauses{n, ctx, s, cs, out}:
      @hn: {n == 4n : Nat} -> {SEM.sq_clauses(~SEM.sem_sub_4, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.branch{n, ctx, outer, q, post}:
      @hn: {n == 4n : Nat} -> {SEM.sub_branch(~SEM.sem_sub_4, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}
    case SV.branches{n, ctx, outer, qs, first, out}:
      @hn: {n == 4n : Nat} -> {SEM.sub_branches(~SEM.sem_sub_4, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.single{n, ctx, cs, pr, cols}:
      @hn: {n == 4n : Nat} -> {SEM.sq_single(~SEM.sem_sub_4, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>}
    case SV.union{n, ctx, qs, prev}:
      @hn: {n == 4n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_4, qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case SV.query{n, ctx, q}:
      @hn: {n == 4n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_query(~SEM.sem_sub_4, ctx, q) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case _:
      Unit

def union_step_4(+ctx: SEM.SCtx, +cs: List<&2, A.CypherQueryClause>, +pr: Maybe<&2, A.CypherProjection>, +qs: List<&2, A.CypherQuery>, +prev: Cols(), +cols: Cols(),
  hs: {SEM.sq_single(~SEM.sem_sub_4, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>},
  hc: {SEM.columns_match(prev, cols) == True{} : Bool},
  r: Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_4, qs, ctx, cols) == R.eval_ok{x} : R.CypherEval<Cols()>}>
) -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_4, A.query_single{cs, pr} <> qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>:
  match r:
    case (+x, hx):
      (x, rbind_c(Cols(), Cols(), SEM.sq_branch(~SEM.sem_sub_4, ctx, A.query_single{cs, pr}), +columns => Bool.pick(R.CypherEval<Cols()>, SEM.columns_match(prev, columns), SEM.sq_union(~SEM.sem_sub_4, qs, ctx, columns), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), cols, x, hs,
        pick_c(Cols(), SEM.columns_match(prev, cols), SEM.sq_union(~SEM.sem_sub_4, qs, ctx, cols), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, x, hc, hx)))

def subq_c_4(q: A.CypherQuery, -ctx: SEM.SCtx, -s: Scope(), -out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_4, SV.branches_of(q), ctx, s, None{}) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> {SEM.sub_check_query(~SEM.sem_sub_4, ctx, s, Some{q}) == R.eval_ok{out} : R.CypherEval<Scope()>}:
  match q:
    case A.query_single{cs, pr}:
      h
    case A.query_union{qs, all}:
      h
def complete_4(-j: SV.Judgment, d: SV.Rule<j>) -> Met_4(j):
  match d:
    case SV.BindEnd{s, m, l, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, Nil{}, l, s}, of) : Met_4(_)
      Unit{}
    case SV.NodeNew{s, m, x, d, one, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_4(_)
      Unit{}
    case SV.NodeMatched{s, x, d, one, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_4(_)
      Unit{}
    case SV.NodeLinked{s, x, d, one, t, rest, l, out, h, hd, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_4(_)
      Unit{}
    case SV.RelNew{s, m, x, v, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_rel{x, v} <> rest, l, out}, of) : Met_4(_)
      Unit{}
    case SV.RelMatched{s, x, t, rest, l, out, h, hl, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out}, of) : Met_4(_)
      Unit{}
    case SV.RelsMatched{s, x, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, True{}} <> rest, l, out}, of) : Met_4(_)
      Unit{}
    case SV.PathNew{s, m, x, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_path{x} <> rest, l, out}, of) : Met_4(_)
      Unit{}
    case SV.DeleteEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, Nil{}}, of) : Met_4(_)
      Unit{}
    case SV.DeleteOne{s, e, es, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, e <> es}, of) : Met_4(_)
      Unit{}
    case SV.ColumnsEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, Nil{}, Nil{}}, of) : Met_4(_)
      Unit{}
    case SV.ColumnStar{s, item, rest, cols, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, cols}, of) : Met_4(_)
      Unit{}
    case SV.ColumnOf{s, item, rest, t, cols, h, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, ST.svar{SEM.item_column(item), t} <> cols}, of) : Met_4(_)
      Unit{}
    case SV.OrdersEnd{s, pairs, keys, g, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, Nil{}}, of) : Met_4(_)
      Unit{}
    case SV.OrderOne{s, pairs, keys, g, e, es, t, h1, e1, h2, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, e <> es}, of) : Met_4(_)
      Unit{}
    case SV.Project{s, distinct, items, where_expr, order, skip, limit, is_with, cols, h0, e1, h1, e2, h2, h3, e3, h4, h5, of}:
      %Equal.sym(SV.Judgment, j, SV.projection{s, A.cypher_projection{distinct, items, where_expr, order, skip, limit}, is_with, SV.after(SEM.items_have_star(items), s, cols)}, of) : Met_4(_)
      Unit{}
    case SV.ArgsEnd{s, types, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, Nil{}, types}, of) : Met_4(_)
      Unit{}
    case SV.ArgUndeclared{s, e, es, t, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, Nil{}}, of) : Met_4(_)
      Unit{}
    case SV.ArgDeclared{s, e, es, d, ds, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, d <> ds}, of) : Met_4(_)
      Unit{}
    case SV.Implicit{params, s, ins, types, es, hi, h, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_4(_)
      Unit{}
    case SV.Explicit{params, s, ins, types, es, hi, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_4(_)
      Unit{}
    case SV.Match{n, ctx, +s, optional, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_match{optional, p, w}}, out}, of) : Met_4(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.MandatoryMatch{n, ctx, +s, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_mandatory_match{p, w}}, out}, of) : Met_4(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.Unwind{n, ctx, +s, +e, +x, +t, e1, h, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, ST.svar{x, ST.st_elem(t)} <> s}, of) : Met_4(_)
      hn => rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, e), t2 => Bool.pick(R.CypherEval<Scope()>, SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t2)} <> s}), t, ST.svar{x, ST.st_elem(t)} <> s, SL.check_complete(e, s, ST.sagg_forbidden{}, t, e1), pick_cf(Scope(), SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t)} <> s}, ST.svar{x, ST.st_elem(t)} <> s, none_has(x, s, h), {==}))
    case SV.With{n, ctx, s, pr, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_with{pr}}, out}, of) : Met_4(_)
      hn => complete1(SV.projection{s, pr, True{}, out}, e)
    case SV.CallProc{n, +params, +procs, +standalone, +s, +ns, +name, +es, +yields, +w, +p, hm, hy, hf, ho, hk, e1, hb, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, SEM.names_svars(SV.yielded(yields, p), s)}, of) : Met_4(_)
      hn => pick_c(Scope(), Bool.or(standalone, Bool.not(SV.implicit(es))), Bool.pick(R.CypherEval<Scope()>, Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}), R.eval_error{SEM.serr("InvalidArgumentPassingMode")}, SEM.names_svars(SV.yielded(yields, p), s), hm, pick_c(Scope(), Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}, SEM.names_svars(SV.yielded(yields, p), s), hy, at_c(Maybe<&2, PE.CypherProcedure>, Scope(), z => SEM.sc_call_found(standalone, z, params, s, es, yields, w), PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), Some{p}, SEM.names_svars(SV.yielded(yields, p), s), hf, pick_cf(Scope(), Bool.and(Bool.and(Bool.not(standalone), SEM.yields_none(yields)), Bool.not(SEM.yields_none_outputs(SV.outputs(p)))), R.eval_error{SEM.serr("UndefinedVariable")}, Bool.pick(R.CypherEval<Scope()>, SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}), SEM.names_svars(SV.yielded(yields, p), s), ho, pick_c(Scope(), SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}, SEM.names_svars(SV.yielded(yields, p), s), hk, rbind_c(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w), ST.st_any{}, SEM.names_svars(SV.yielded(yields, p), s), complete1(SV.arguments{params, s, SV.inputs(p), SV.input_types(p), es}, e1), pick_cf(Scope(), SV.rebinds(SV.yielded(yields, p), s), R.eval_error{SEM.serr("VariableAlreadyBound")}, SEM.after_type(SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), SEM.names_svars(SV.yielded(yields, p), s)), SEM.names_svars(SV.yielded(yields, p), s), hb, rbind_c(ST.SType, Scope(), SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), t2 => R.eval_ok{SEM.names_svars(SV.yielded(yields, p), s)}, ST.st_bool{}, SEM.names_svars(SV.yielded(yields, p), s), where_complete(SEM.names_svars(SV.yielded(yields, p), s), w, e2), {==}))))))))
    case SV.Subquery{m, +ctx, +s, tokens, +q, +out, hp, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{1n+m, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}, of) : Met_4(_)
      hn => at_c(Maybe<&2, A.CypherQuery>, Scope(), z => SEM.sub_check_query(~SEM.sem_sub_3, ctx, s, z), SEM.sub_parse(tokens), Some{q}, out, hp, subq_c_3(q, ctx, s, out, complete_3(SV.branches{m, ctx, s, SV.branches_of(q), None{}, out}, e)(succ_inj(m, 3n, hn))))
    case SV.Create{s, p, out, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_create{p}, out}, of) : Met_4(_)
      Unit{}
    case SV.Merge{s, p, actions, out, t, u, e1, h, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_merge{p, actions}, out}, of) : Met_4(_)
      Unit{}
    case SV.Set{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_set{items}, s}, of) : Met_4(_)
      Unit{}
    case SV.Remove{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_remove{items}, s}, of) : Met_4(_)
      Unit{}
    case SV.Delete{s, detach, es, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_delete{detach, es}, s}, of) : Met_4(_)
      Unit{}
    case SV.Foreach{s, x, e, us, t, inner, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_foreach{x, e, us}, s}, of) : Met_4(_)
      Unit{}
    case SV.UpdatesEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, Nil{}, s}, of) : Met_4(_)
      Unit{}
    case SV.UpdatesMore{s, u, us, s1, out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, u <> us, out}, of) : Met_4(_)
      Unit{}
    case SV.Updating{n, ctx, s, u, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_updating{u}, out}, of) : Met_4(_)
      hn => complete1(SV.updates{s, [u], out}, e)
    case SV.ClausesEnd{n, ctx, s, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, Nil{}, s}, of) : Met_4(_)
      hn => {==}
    case SV.ClausesMore{n, +ctx, +s, +c, +cs, +s1, +out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, c <> cs, out}, of) : Met_4(_)
      +hn => rbind_c(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_4, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_4, cs, ctx, next), s1, out, complete_4(SV.clause{n, ctx, s, c, s1}, e1)(hn), complete_4(SV.clauses{n, ctx, s1, cs, out}, e2)(hn))
    case SV.BranchUnit{n, +ctx, +outer, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, None{}}, None{}}, of) : Met_4(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_4, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), s1, None{}, complete_4(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e)(hn), {==})
    case SV.BranchReturns{n, +ctx, +outer, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, Some{pr}}, Some{post}}, of) : Met_4(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_4, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), s1, Some{post}, complete_4(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e1)(hn), rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, Some{post}, complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.BranchesNone{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, None{}, outer}, of) : Met_4(_)
      hn => {==}
    case SV.BranchesUnit{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{None{}}, outer}, of) : Met_4(_)
      hn => {==}
    case SV.BranchesJoin{n, ctx, +outer, +cols, h, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{Some{cols}}, List.append(&2, ST.SVar, cols, outer)}, of) : Met_4(_)
      hn => pick_cf(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, List.append(&2, ST.SVar, cols, outer), h, {==})
    case SV.BranchesMore{n, +ctx, +outer, +q, +qs, +first, +post, +out, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, q <> qs, first, out}, of) : Met_4(_)
      +hn => rbind_c(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_4, ctx, outer, q), +post2 => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post2), SEM.sub_branches(~SEM.sem_sub_4, qs, ctx, outer, SEM.sub_keep(first, post2)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), post, out, complete_4(SV.branch{n, ctx, outer, q, post}, e1)(hn), pick_c(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_4, qs, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, out, h, complete_4(SV.branches{n, ctx, outer, qs, SEM.sub_keep(first, post), out}, e2)(hn)))
    case SV.Single{n, +ctx, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, None{}, None{}}, of) : Met_4(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_4, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, None{}), s1, None{}, complete_4(SV.clauses{n, ctx, Nil{}, cs, s1}, e)(hn), {==})
    case SV.SingleReturns{n, +ctx, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, Some{pr}, SV.columns_of(SEM.projection_has_star(pr), post)}, of) : Met_4(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_4, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, Some{pr}), s1, SV.columns_of(SEM.projection_has_star(pr), post), complete_4(SV.clauses{n, ctx, Nil{}, cs, s1}, e1)(hn), rbind_c(Scope(), Cols(), SEM.sproj(s1, pr, False{}), post2 => R.eval_ok{Bool.pick(Cols(), SEM.projection_has_star(pr), None{}, Some{SEM.scope_names(post2)})}, post, SV.columns_of(SEM.projection_has_star(pr), post), complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.UnionEnd{n, ctx, prev, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, Nil{}, prev}, of) : Met_4(_)
      hn => (prev, {==})
    case SV.UnionMore{n, +ctx, +cs, +pr, +qs, prev, +cols, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, A.query_single{cs, pr} <> qs, prev}, of) : Met_4(_)
      +hn => union_step_4(ctx, cs, pr, qs, prev, cols, complete_4(SV.single{n, ctx, cs, pr, cols}, e1)(hn), h, complete_4(SV.union{n, ctx, qs, cols}, e2)(hn))
    case SV.QuerySingle{n, ctx, cs, pr, +cols, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_single{cs, pr}}, of) : Met_4(_)
      hn => (cols, complete_4(SV.single{n, ctx, cs, pr, cols}, e)(hn))
    case SV.QueryUnion{n, ctx, qs, all, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_union{qs, all}}, of) : Met_4(_)
      hn => complete_4(SV.union{n, ctx, qs, None{}}, e)(hn)

# --- depth 5: soundness --------------------------------------------------------------------

def clauses_sound_5(cs: List<&2, A.CypherQueryClause>, +ctx: SEM.SCtx, +s: Scope(), +out: Scope(), h: {SEM.sq_clauses(~SEM.sem_sub_5, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.clauses{5n, ctx, s, cs, out}>:
  match cs:
    case Nil{}:
      out_eq(z => SV.clauses{5n, ctx, s, Nil{}, z}, s, out, ok_inj(Scope(), s, out, h), SV.ClausesEnd{5n, ctx, s, {==}})
    case +c <> +rest:
      rbind_k(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_5, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_5, rest, ctx, next), out, SV.Rule<SV.clauses{5n, ctx, s, c <> rest, out}>, h, +s1 => h1 => h2 =>
        SV.ClausesMore{5n, ctx, s, c, rest, s1, out, clause_sound(~SEM.sem_sub_5, 5n, hook_sound_5, ctx, s, c, s1, h1), clauses_sound_5(rest, ctx, s1, out, h2), {==}})


# --- depth 5: completeness ----------------------------------------------------------------------

def Met_5(j: SV.Judgment) -> Type:
  match j:
    case SV.clause{n, ctx, s, c, out}:
      @hn: {n == 5n : Nat} -> {SEM.sq_clause(~SEM.sem_sub_5, ctx, s, c) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.clauses{n, ctx, s, cs, out}:
      @hn: {n == 5n : Nat} -> {SEM.sq_clauses(~SEM.sem_sub_5, cs, ctx, s) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.branch{n, ctx, outer, q, post}:
      @hn: {n == 5n : Nat} -> {SEM.sub_branch(~SEM.sem_sub_5, ctx, outer, q) == R.eval_ok{post} : R.CypherEval<Maybe<&2, Scope()>>}
    case SV.branches{n, ctx, outer, qs, first, out}:
      @hn: {n == 5n : Nat} -> {SEM.sub_branches(~SEM.sem_sub_5, qs, ctx, outer, first) == R.eval_ok{out} : R.CypherEval<Scope()>}
    case SV.single{n, ctx, cs, pr, cols}:
      @hn: {n == 5n : Nat} -> {SEM.sq_single(~SEM.sem_sub_5, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>}
    case SV.union{n, ctx, qs, prev}:
      @hn: {n == 5n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_5, qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case SV.query{n, ctx, q}:
      @hn: {n == 5n : Nat} -> Sigma<&1, &1, Cols(), x => {SEM.sq_query(~SEM.sem_sub_5, ctx, q) == R.eval_ok{x} : R.CypherEval<Cols()>}>
    case _:
      Unit

def union_step_5(+ctx: SEM.SCtx, +cs: List<&2, A.CypherQueryClause>, +pr: Maybe<&2, A.CypherProjection>, +qs: List<&2, A.CypherQuery>, +prev: Cols(), +cols: Cols(),
  hs: {SEM.sq_single(~SEM.sem_sub_5, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>},
  hc: {SEM.columns_match(prev, cols) == True{} : Bool},
  r: Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_5, qs, ctx, cols) == R.eval_ok{x} : R.CypherEval<Cols()>}>
) -> Sigma<&1, &1, Cols(), x => {SEM.sq_union(~SEM.sem_sub_5, A.query_single{cs, pr} <> qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}>:
  match r:
    case (+x, hx):
      (x, rbind_c(Cols(), Cols(), SEM.sq_branch(~SEM.sem_sub_5, ctx, A.query_single{cs, pr}), +columns => Bool.pick(R.CypherEval<Cols()>, SEM.columns_match(prev, columns), SEM.sq_union(~SEM.sem_sub_5, qs, ctx, columns), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), cols, x, hs,
        pick_c(Cols(), SEM.columns_match(prev, cols), SEM.sq_union(~SEM.sem_sub_5, qs, ctx, cols), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, x, hc, hx)))

def subq_c_5(q: A.CypherQuery, -ctx: SEM.SCtx, -s: Scope(), -out: Scope(), h: {SEM.sub_branches(~SEM.sem_sub_5, SV.branches_of(q), ctx, s, None{}) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> {SEM.sub_check_query(~SEM.sem_sub_5, ctx, s, Some{q}) == R.eval_ok{out} : R.CypherEval<Scope()>}:
  match q:
    case A.query_single{cs, pr}:
      h
    case A.query_union{qs, all}:
      h
def complete_5(-j: SV.Judgment, d: SV.Rule<j>) -> Met_5(j):
  match d:
    case SV.BindEnd{s, m, l, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, Nil{}, l, s}, of) : Met_5(_)
      Unit{}
    case SV.NodeNew{s, m, x, d, one, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_5(_)
      Unit{}
    case SV.NodeMatched{s, x, d, one, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_5(_)
      Unit{}
    case SV.NodeLinked{s, x, d, one, t, rest, l, out, h, hd, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}, of) : Met_5(_)
      Unit{}
    case SV.RelNew{s, m, x, v, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_rel{x, v} <> rest, l, out}, of) : Met_5(_)
      Unit{}
    case SV.RelMatched{s, x, t, rest, l, out, h, hl, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, False{}} <> rest, l, out}, of) : Met_5(_)
      Unit{}
    case SV.RelsMatched{s, x, t, rest, l, out, h, hk, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, SEM.smode_match{}, SEM.sb_rel{x, True{}} <> rest, l, out}, of) : Met_5(_)
      Unit{}
    case SV.PathNew{s, m, x, rest, l, out, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.binds{s, m, SEM.sb_path{x} <> rest, l, out}, of) : Met_5(_)
      Unit{}
    case SV.DeleteEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, Nil{}}, of) : Met_5(_)
      Unit{}
    case SV.DeleteOne{s, e, es, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.deletes{s, e <> es}, of) : Met_5(_)
      Unit{}
    case SV.ColumnsEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, Nil{}, Nil{}}, of) : Met_5(_)
      Unit{}
    case SV.ColumnStar{s, item, rest, cols, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, cols}, of) : Met_5(_)
      Unit{}
    case SV.ColumnOf{s, item, rest, t, cols, h, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.columns{s, item <> rest, ST.svar{SEM.item_column(item), t} <> cols}, of) : Met_5(_)
      Unit{}
    case SV.OrdersEnd{s, pairs, keys, g, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, Nil{}}, of) : Met_5(_)
      Unit{}
    case SV.OrderOne{s, pairs, keys, g, e, es, t, h1, e1, h2, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.orders{s, pairs, keys, g, e <> es}, of) : Met_5(_)
      Unit{}
    case SV.Project{s, distinct, items, where_expr, order, skip, limit, is_with, cols, h0, e1, h1, e2, h2, h3, e3, h4, h5, of}:
      %Equal.sym(SV.Judgment, j, SV.projection{s, A.cypher_projection{distinct, items, where_expr, order, skip, limit}, is_with, SV.after(SEM.items_have_star(items), s, cols)}, of) : Met_5(_)
      Unit{}
    case SV.ArgsEnd{s, types, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, Nil{}, types}, of) : Met_5(_)
      Unit{}
    case SV.ArgUndeclared{s, e, es, t, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, Nil{}}, of) : Met_5(_)
      Unit{}
    case SV.ArgDeclared{s, e, es, d, ds, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.args{s, e <> es, d <> ds}, of) : Met_5(_)
      Unit{}
    case SV.Implicit{params, s, ins, types, es, hi, h, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_5(_)
      Unit{}
    case SV.Explicit{params, s, ins, types, es, hi, h, e, of}:
      %Equal.sym(SV.Judgment, j, SV.arguments{params, s, ins, types, es}, of) : Met_5(_)
      Unit{}
    case SV.Match{n, ctx, +s, optional, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_match{optional, p, w}}, out}, of) : Met_5(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.MandatoryMatch{n, ctx, +s, +p, +w, +t, +out, e1, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_mandatory_match{p, w}}, out}, of) : Met_5(_)
      hn => rbind_c(Scope(), Scope(), SEM.after_type(SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), s), +outer => SEM.sc_match_bound(outer, p, w), s, out, rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, A.expr_exists{p}), t2 => R.eval_ok{s}, t, s, SL.check_complete(A.expr_exists{p}, s, ST.sagg_forbidden{}, t, e1), {==}), rbind_c(Scope(), Scope(), SEM.bind_go(SEM.pattern_binds(p), SEM.smode_match{}, s, Nil{}), +next => SEM.after_type(SEM.where_check(next, w), next), out, out, complete1(SV.binds{s, SEM.smode_match{}, SEM.pattern_binds(p), Nil{}, out}, e2), rbind_c(ST.SType, Scope(), SEM.where_check(out, w), t2 => R.eval_ok{out}, ST.st_bool{}, out, where_complete(out, w, e3), {==})))
    case SV.Unwind{n, ctx, +s, +e, +x, +t, e1, h, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_unwind{e, x}}, ST.svar{x, ST.st_elem(t)} <> s}, of) : Met_5(_)
      hn => rbind_c(ST.SType, Scope(), SEM.sx_value(s, ST.sagg_forbidden{}, e), t2 => Bool.pick(R.CypherEval<Scope()>, SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t2)} <> s}), t, ST.svar{x, ST.st_elem(t)} <> s, SL.check_complete(e, s, ST.sagg_forbidden{}, t, e1), pick_cf(Scope(), SEM.scope_has(x, s), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{ST.svar{x, ST.st_elem(t)} <> s}, ST.svar{x, ST.st_elem(t)} <> s, none_has(x, s, h), {==}))
    case SV.With{n, ctx, s, pr, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_reading{A.clause_with{pr}}, out}, of) : Met_5(_)
      hn => complete1(SV.projection{s, pr, True{}, out}, e)
    case SV.CallProc{n, +params, +procs, +standalone, +s, +ns, +name, +es, +yields, +w, +p, hm, hy, hf, ho, hk, e1, hb, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, SEM.sctx{params, procs, standalone}, s, A.clause_reading{A.clause_call{A.cypher_procedure_call{ns, name, es, yields, w}}}, SEM.names_svars(SV.yielded(yields, p), s)}, of) : Met_5(_)
      hn => pick_c(Scope(), Bool.or(standalone, Bool.not(SV.implicit(es))), Bool.pick(R.CypherEval<Scope()>, Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}), R.eval_error{SEM.serr("InvalidArgumentPassingMode")}, SEM.names_svars(SV.yielded(yields, p), s), hm, pick_c(Scope(), Bool.or(standalone, Bool.not(SV.yields_all(yields))), SEM.sc_call_found(standalone, PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), params, s, es, yields, w), R.eval_error{SEM.serr("UnexpectedSyntax")}, SEM.names_svars(SV.yielded(yields, p), s), hy, at_c(Maybe<&2, PE.CypherProcedure>, Scope(), z => SEM.sc_call_found(standalone, z, params, s, es, yields, w), PE.procedure_find(A.cypher_procedure_call{ns, name, es, yields, w}, procs), Some{p}, SEM.names_svars(SV.yielded(yields, p), s), hf, pick_cf(Scope(), Bool.and(Bool.and(Bool.not(standalone), SEM.yields_none(yields)), Bool.not(SEM.yields_none_outputs(SV.outputs(p)))), R.eval_error{SEM.serr("UndefinedVariable")}, Bool.pick(R.CypherEval<Scope()>, SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}), SEM.names_svars(SV.yielded(yields, p), s), ho, pick_c(Scope(), SEM.yields_known(yields, SV.outputs(p)), SEM.rbind(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w)), R.eval_error{SEM.serr("UnknownProcedureOutput")}, SEM.names_svars(SV.yielded(yields, p), s), hk, rbind_c(ST.SType, Scope(), SEM.call_arguments_check(params, s, SV.inputs(p), SV.input_types(p), es), t => SEM.call_yield_scope(s, SV.yielded(yields, p), w), ST.st_any{}, SEM.names_svars(SV.yielded(yields, p), s), complete1(SV.arguments{params, s, SV.inputs(p), SV.input_types(p), es}, e1), pick_cf(Scope(), SV.rebinds(SV.yielded(yields, p), s), R.eval_error{SEM.serr("VariableAlreadyBound")}, SEM.after_type(SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), SEM.names_svars(SV.yielded(yields, p), s)), SEM.names_svars(SV.yielded(yields, p), s), hb, rbind_c(ST.SType, Scope(), SEM.where_check(SEM.names_svars(SV.yielded(yields, p), s), w), t2 => R.eval_ok{SEM.names_svars(SV.yielded(yields, p), s)}, ST.st_bool{}, SEM.names_svars(SV.yielded(yields, p), s), where_complete(SEM.names_svars(SV.yielded(yields, p), s), w, e2), {==}))))))))
    case SV.Subquery{m, +ctx, +s, tokens, +q, +out, hp, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{1n+m, ctx, s, A.clause_reading{A.clause_subquery{tokens}}, out}, of) : Met_5(_)
      hn => at_c(Maybe<&2, A.CypherQuery>, Scope(), z => SEM.sub_check_query(~SEM.sem_sub_4, ctx, s, z), SEM.sub_parse(tokens), Some{q}, out, hp, subq_c_4(q, ctx, s, out, complete_4(SV.branches{m, ctx, s, SV.branches_of(q), None{}, out}, e)(succ_inj(m, 4n, hn))))
    case SV.Create{s, p, out, t, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_create{p}, out}, of) : Met_5(_)
      Unit{}
    case SV.Merge{s, p, actions, out, t, u, e1, h, e2, e3, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_merge{p, actions}, out}, of) : Met_5(_)
      Unit{}
    case SV.Set{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_set{items}, s}, of) : Met_5(_)
      Unit{}
    case SV.Remove{s, items, t, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_remove{items}, s}, of) : Met_5(_)
      Unit{}
    case SV.Delete{s, detach, es, e, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_delete{detach, es}, s}, of) : Met_5(_)
      Unit{}
    case SV.Foreach{s, x, e, us, t, inner, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.update{s, A.clause_foreach{x, e, us}, s}, of) : Met_5(_)
      Unit{}
    case SV.UpdatesEnd{s, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, Nil{}, s}, of) : Met_5(_)
      Unit{}
    case SV.UpdatesMore{s, u, us, s1, out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.updates{s, u <> us, out}, of) : Met_5(_)
      Unit{}
    case SV.Updating{n, ctx, s, u, out, e, of}:
      %Equal.sym(SV.Judgment, j, SV.clause{n, ctx, s, A.clause_updating{u}, out}, of) : Met_5(_)
      hn => complete1(SV.updates{s, [u], out}, e)
    case SV.ClausesEnd{n, ctx, s, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, Nil{}, s}, of) : Met_5(_)
      hn => {==}
    case SV.ClausesMore{n, +ctx, +s, +c, +cs, +s1, +out, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.clauses{n, ctx, s, c <> cs, out}, of) : Met_5(_)
      +hn => rbind_c(Scope(), Scope(), SEM.sq_clause(~SEM.sem_sub_5, ctx, s, c), next => SEM.sq_clauses(~SEM.sem_sub_5, cs, ctx, next), s1, out, complete_5(SV.clause{n, ctx, s, c, s1}, e1)(hn), complete_5(SV.clauses{n, ctx, s1, cs, out}, e2)(hn))
    case SV.BranchUnit{n, +ctx, +outer, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, None{}}, None{}}, of) : Met_5(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_5, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, None{}), s1, None{}, complete_5(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e)(hn), {==})
    case SV.BranchReturns{n, +ctx, +outer, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branch{n, ctx, outer, A.query_single{cs, Some{pr}}, Some{post}}, of) : Met_5(_)
      hn => rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sq_clauses(~SEM.sem_sub_5, cs, ctx, SV.start(cs, outer)), scope => SEM.sub_branch_post(scope, Some{pr}), s1, Some{post}, complete_5(SV.clauses{n, ctx, SV.start(cs, outer), cs, s1}, e1)(hn), rbind_c(Scope(), Maybe<&2, Scope()>, SEM.sproj(s1, pr, False{}), x => R.eval_ok{Some{x}}, post, Some{post}, complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.BranchesNone{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, None{}, outer}, of) : Met_5(_)
      hn => {==}
    case SV.BranchesUnit{n, ctx, outer, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{None{}}, outer}, of) : Met_5(_)
      hn => {==}
    case SV.BranchesJoin{n, ctx, +outer, +cols, h, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, Nil{}, Some{Some{cols}}, List.append(&2, ST.SVar, cols, outer)}, of) : Met_5(_)
      hn => pick_cf(Scope(), SEM.names_bound_in(SEM.scope_names(cols), outer), R.eval_error{SEM.serr("VariableAlreadyBound")}, R.eval_ok{List.append(&2, ST.SVar, cols, outer)}, List.append(&2, ST.SVar, cols, outer), h, {==})
    case SV.BranchesMore{n, +ctx, +outer, +q, +qs, +first, +post, +out, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.branches{n, ctx, outer, q <> qs, first, out}, of) : Met_5(_)
      +hn => rbind_c(Maybe<&2, Scope()>, Scope(), SEM.sub_branch(~SEM.sem_sub_5, ctx, outer, q), +post2 => Bool.pick(R.CypherEval<Scope()>, SEM.sub_agrees(first, post2), SEM.sub_branches(~SEM.sem_sub_5, qs, ctx, outer, SEM.sub_keep(first, post2)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), post, out, complete_5(SV.branch{n, ctx, outer, q, post}, e1)(hn), pick_c(Scope(), SEM.sub_agrees(first, post), SEM.sub_branches(~SEM.sem_sub_5, qs, ctx, outer, SEM.sub_keep(first, post)), R.eval_error{SEM.serr("DifferentColumnsInUnion")}, out, h, complete_5(SV.branches{n, ctx, outer, qs, SEM.sub_keep(first, post), out}, e2)(hn)))
    case SV.Single{n, +ctx, +cs, +s1, e, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, None{}, None{}}, of) : Met_5(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_5, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, None{}), s1, None{}, complete_5(SV.clauses{n, ctx, Nil{}, cs, s1}, e)(hn), {==})
    case SV.SingleReturns{n, +ctx, +cs, +pr, +s1, +post, e1, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.single{n, ctx, cs, Some{pr}, SV.columns_of(SEM.projection_has_star(pr), post)}, of) : Met_5(_)
      hn => rbind_c(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_5, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, Some{pr}), s1, SV.columns_of(SEM.projection_has_star(pr), post), complete_5(SV.clauses{n, ctx, Nil{}, cs, s1}, e1)(hn), rbind_c(Scope(), Cols(), SEM.sproj(s1, pr, False{}), post2 => R.eval_ok{Bool.pick(Cols(), SEM.projection_has_star(pr), None{}, Some{SEM.scope_names(post2)})}, post, SV.columns_of(SEM.projection_has_star(pr), post), complete1(SV.projection{s1, pr, False{}, post}, e2), {==}))
    case SV.UnionEnd{n, ctx, prev, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, Nil{}, prev}, of) : Met_5(_)
      hn => (prev, {==})
    case SV.UnionMore{n, +ctx, +cs, +pr, +qs, prev, +cols, e1, h, e2, of}:
      %Equal.sym(SV.Judgment, j, SV.union{n, ctx, A.query_single{cs, pr} <> qs, prev}, of) : Met_5(_)
      +hn => union_step_5(ctx, cs, pr, qs, prev, cols, complete_5(SV.single{n, ctx, cs, pr, cols}, e1)(hn), h, complete_5(SV.union{n, ctx, qs, cols}, e2)(hn))
    case SV.QuerySingle{n, ctx, cs, pr, +cols, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_single{cs, pr}}, of) : Met_5(_)
      hn => (cols, complete_5(SV.single{n, ctx, cs, pr, cols}, e)(hn))
    case SV.QueryUnion{n, ctx, qs, all, e, of}:
      %Equal.sym(SV.Judgment, j, SV.query{n, ctx, A.query_union{qs, all}}, of) : Met_5(_)
      hn => complete_5(SV.union{n, ctx, qs, None{}}, e)(hn)

# --- the top: queries --------------------------------------------------------------------------

def single_sound(+cs: List<&2, A.CypherQueryClause>, pr: Maybe<&2, A.CypherProjection>, +ctx: SEM.SCtx, +cols: Cols(), h: {SEM.sq_single(~SEM.sem_sub_5, ctx, cs, pr) == R.eval_ok{cols} : R.CypherEval<Cols()>}) -> SV.Rule<SV.single{5n, ctx, cs, pr, cols}>:
  match pr:
    case None{}:
      rbind_k(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_5, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, None{}), cols, SV.Rule<SV.single{5n, ctx, cs, None{}, cols}>, h, +s1 => hc => hp =>
        jeq(Cols(), z => SV.single{5n, ctx, cs, None{}, z}, None{}, cols, ok_inj(Cols(), None{}, cols, hp),
          SV.Single{5n, ctx, cs, s1, clauses_sound_5(cs, ctx, Nil{}, s1, hc), {==}}))
    case Some{+p}:
      rbind_k(Scope(), Cols(), SEM.sq_clauses(~SEM.sem_sub_5, cs, ctx, Nil{}), scope => SEM.sq_projection(scope, Some{p}), cols, SV.Rule<SV.single{5n, ctx, cs, Some{p}, cols}>, h, +s1 => hc => hp =>
        rbind_k(Scope(), Cols(), SEM.sproj(s1, p, False{}), post => R.eval_ok{Bool.pick(Cols(), SEM.projection_has_star(p), None{}, Some{SEM.scope_names(post)})}, cols, SV.Rule<SV.single{5n, ctx, cs, Some{p}, cols}>, hp, +post => hx => he =>
          jeq(Cols(), z => SV.single{5n, ctx, cs, Some{p}, z}, SV.columns_of(SEM.projection_has_star(p), post), cols, ok_inj(Cols(), SV.columns_of(SEM.projection_has_star(p), post), cols, he),
            SV.SingleReturns{5n, ctx, cs, p, s1, post, clauses_sound_5(cs, ctx, Nil{}, s1, hc), proj_sound(s1, p, False{}, post, hx), {==}})))

def union_sound(qs: List<&2, A.CypherQuery>, +ctx: SEM.SCtx, +prev: Cols(), x: Cols(), h: {SEM.sq_union(~SEM.sem_sub_5, qs, ctx, prev) == R.eval_ok{x} : R.CypherEval<Cols()>}) -> SV.Rule<SV.union{5n, ctx, qs, prev}>:
  match qs:
    case Nil{}:
      SV.UnionEnd{5n, ctx, prev, {==}}
    case A.query_single{+cs, +pr} <> +rest:
      rbind_k(Cols(), Cols(), SEM.sq_branch(~SEM.sem_sub_5, ctx, A.query_single{cs, pr}), +columns => Bool.pick(R.CypherEval<Cols()>, SEM.columns_match(prev, columns), SEM.sq_union(~SEM.sem_sub_5, rest, ctx, columns), R.eval_error{SEM.serr("DifferentColumnsInUnion")}), x, SV.Rule<SV.union{5n, ctx, A.query_single{cs, pr} <> rest, prev}>, h, +cols => hb => h2 =>
        pick_ok_k(Cols(), SEM.columns_match(prev, cols), SEM.sq_union(~SEM.sem_sub_5, rest, ctx, cols), SEM.serr("DifferentColumnsInUnion"), x, SV.Rule<SV.union{5n, ctx, A.query_single{cs, pr} <> rest, prev}>, h2, hc => h3 =>
          SV.UnionMore{5n, ctx, cs, pr, rest, prev, cols, single_sound(cs, pr, ctx, cols, hb), hc, union_sound(rest, ctx, cols, x, h3), {==}}))
    case A.query_union{qs2, all} <> rest:
      no_err(Cols(), SV.Rule<SV.union{5n, ctx, A.query_union{qs2, all} <> rest, prev}>, SEM.serr("InvalidClauseComposition"), x, h)

def query_sound(q: A.CypherQuery, +ctx: SEM.SCtx, +x: Cols(), h: {SEM.sq_query(~SEM.sem_sub_5, ctx, q) == R.eval_ok{x} : R.CypherEval<Cols()>}) -> SV.Rule<SV.query{5n, ctx, q}>:
  match q:
    case A.query_single{+cs, +pr}:
      SV.QuerySingle{5n, ctx, cs, pr, x, single_sound(cs, pr, ctx, x, h), {==}}
    case A.query_union{+qs, all}:
      SV.QueryUnion{5n, ctx, qs, all, union_sound(qs, ctx, None{}, x, h), {==}}

def L.check_sound(q, params, procedures, b, h):
  pick_ok_k(Bool, SV.ends_well(q), SEM.rbind(Cols(), Bool, SEM.sq_query(~SEM.sem_sub_5, SV.ctx_of(q, SEM.binding_names(params), procedures), q), columns => R.eval_ok{True{}}), R.runtime_semantic_error{"SyntaxError", "InvalidClauseComposition"}, b, SV.ValidWithin(5n, q, SEM.binding_names(params), procedures), h, he => h2 =>
    rbind_k(Cols(), Bool, SEM.sq_query(~SEM.sem_sub_5, SV.ctx_of(q, SEM.binding_names(params), procedures), q), columns => R.eval_ok{True{}}, b, SV.ValidWithin(5n, q, SEM.binding_names(params), procedures), h2, +x => hq => hb =>
      (he, query_sound(q, SV.ctx_of(q, SEM.binding_names(params), procedures), x, hq))))

# --- The laws ------------------------------------------------------------------------------------

def top_c(+q: A.CypherQuery, +ctx: SEM.SCtx, he: {SV.ends_well(q) == True{} : Bool}, r: Sigma<&1, &1, Cols(), x => {SEM.sq_query(~SEM.sem_sub_5, ctx, q) == R.eval_ok{x} : R.CypherEval<Cols()>}>) -> {Bool.pick(R.CypherEval<Bool>, SV.ends_well(q), SEM.rbind(Cols(), Bool, SEM.sq_query(~SEM.sem_sub_5, ctx, q), columns => R.eval_ok{True{}}), R.eval_error{R.runtime_semantic_error{"SyntaxError", "InvalidClauseComposition"}}) == R.eval_ok{True{}} : R.CypherEval<Bool>}:
  match r:
    case (x, hq):
      pick_c(Bool, SV.ends_well(q), SEM.rbind(Cols(), Bool, SEM.sq_query(~SEM.sem_sub_5, ctx, q), columns => R.eval_ok{True{}}), R.eval_error{R.runtime_semantic_error{"SyntaxError", "InvalidClauseComposition"}}, True{}, he,
        rbind_c(Cols(), Bool, SEM.sq_query(~SEM.sem_sub_5, ctx, q), columns => R.eval_ok{True{}}, x, True{}, hq, {==}))

def L.check_complete(q, params, procedures, v):
  match v:
    case (he, d):
      top_c(q, SV.ctx_of(q, SEM.binding_names(params), procedures), he, complete_5(SV.query{5n, SV.ctx_of(q, SEM.binding_names(params), procedures), q}, d)({==}))

# a derivation n deep, n at most 5, is one 5 deep
def up_within(n: Nat, +q: A.CypherQuery, +params: List<&2, String>, +procedures: List<&2, PE.CypherProcedure>, v: SV.ValidWithin(n, q, params, procedures)) -> SV.ValidWithin(1n+n, q, params, procedures):
  match v:
    case (he, d):
      (he, weaken(SV.query{n, SV.ctx_of(q, params, procedures), q}, d))

def to_5(n: Nat, +q: A.CypherQuery, +params: List<&2, String>, +procedures: List<&2, PE.CypherProcedure>, hn: {Nat.is_le(n, 5n) == True{} : Bool}, v: SV.ValidWithin(n, q, params, procedures)) -> SV.ValidWithin(5n, q, params, procedures):
  match n:
    case 0n:
      up_within(4n, q, params, procedures, up_within(3n, q, params, procedures, up_within(2n, q, params, procedures, up_within(1n, q, params, procedures, up_within(0n, q, params, procedures, v)))))
    case 1n+a:
      match a:
        case 0n:
          up_within(4n, q, params, procedures, up_within(3n, q, params, procedures, up_within(2n, q, params, procedures, up_within(1n, q, params, procedures, v))))
        case 1n+b:
          match b:
            case 0n:
              up_within(4n, q, params, procedures, up_within(3n, q, params, procedures, up_within(2n, q, params, procedures, v)))
            case 1n+c:
              match c:
                case 0n:
                  up_within(4n, q, params, procedures, up_within(3n, q, params, procedures, v))
                case 1n+d:
                  match d:
                    case 0n:
                      up_within(4n, q, params, procedures, v)
                    case 1n+e:
                      match e:
                        case 0n:
                          v
                        case 1n+f:
                          ft(SV.ValidWithin(5n, q, params, procedures), hn)

def L.check_complete_within(q, params, procedures, n, hn, v):
  L.check_complete(q, params, procedures, to_5(n, q, SEM.binding_names(params), procedures, hn, v))

def L.reject_right(q, params, procedures, e, h, n, hn, v):
  no_err(Bool, Empty, e, True{}, Equal.trans(R.CypherEval<Bool>, R.eval_error{e}, SEM.check_query(q, params, procedures), R.eval_ok{True{}}, Equal.sym(R.CypherEval<Bool>, SEM.check_query(q, params, procedures), R.eval_error{e}, h), L.check_complete_within(q, params, procedures, n, hn, v)))
