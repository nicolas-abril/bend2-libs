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
  @u: Scope() -> @-out: Scope() -> @h: {SEM.bind_go(rest, mode, u, l) == R.eval_ok{out} : R.CypherEval<Scope()>} -> SV.Rule<SV.binds{u, mode, rest, l, out}>

def node_sound(found: Maybe<&2, ST.SType>, mode: SEM.SMode, +x: String, +d: Bool, +one: Bool, +s: Scope(), -rest: List<&2, SEM.SBind>, -l: List<&2, String>, -out: Scope(), -u: Scope(),
  hf: {ST.scope_get(x, s) == found : Maybe<&2, ST.SType>},
  hu: {SEM.bind_node(found, mode, x, d, one, s) == R.eval_ok{u} : R.CypherEval<Scope()>},
  hb: {SEM.bind_go(rest, mode, u, l) == R.eval_ok{out} : R.CypherEval<Scope()>},
  ih: BindsIH(mode, rest, l)
) -> SV.Rule<SV.binds{s, mode, SEM.sb_node{x, d, one} <> rest, l, out}>:
  match found:
    case None{}:
      SV.NodeNew{s, mode, x, d, one, rest, l, out, hf, ih(ST.svar{x, ST.st_node{}} <> s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, mode, z, l), u, ST.svar{x, ST.st_node{}} <> s, out, Equal.sym(Scope(), ST.svar{x, ST.st_node{}} <> s, u, ok_inj(Scope(), ST.svar{x, ST.st_node{}} <> s, u, hu)), hb)), {==}}
    case Some{t}:
      match mode:
        case SEM.smode_match{}:
          pick_ok_k(Scope(), ST.holds_node(t), R.eval_ok{s}, SEM.serr("VariableTypeConflict"), u, SV.Rule<SV.binds{s, SEM.smode_match{}, SEM.sb_node{x, d, one} <> rest, l, out}>, hu, hc => ha =>
            SV.NodeMatched{s, x, d, one, t, rest, l, out, hf, hc, ih(s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, SEM.smode_match{}, z, l), u, s, out, Equal.sym(Scope(), s, u, ok_inj(Scope(), s, u, ha)), hb)), {==}})
        case SEM.smode_create{}:
          pick_err_k(Scope(), Bool.or(d, one), SEM.serr("VariableAlreadyBound"), SEM.bind_existing(ST.holds_node(t), s), u, SV.Rule<SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}>, hu, hd => hu2 =>
            pick_ok_k(Scope(), ST.holds_node(t), R.eval_ok{s}, SEM.serr("VariableTypeConflict"), u, SV.Rule<SV.binds{s, SEM.smode_create{}, SEM.sb_node{x, d, one} <> rest, l, out}>, hu2, hc => ha =>
              SV.NodeLinked{s, x, d, one, t, rest, l, out, hf, hd, hc, ih(s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, SEM.smode_create{}, z, l), u, s, out, Equal.sym(Scope(), s, u, ok_inj(Scope(), s, u, ha)), hb)), {==}}))

def rel_sound(found: Maybe<&2, ST.SType>, mode: SEM.SMode, +v: Bool, lf: Bool, +x: String, +s: Scope(), -rest: List<&2, SEM.SBind>, -l: List<&2, String>, -out: Scope(), -u: Scope(),
  hf: {ST.scope_get(x, s) == found : Maybe<&2, ST.SType>},
  hl: {List.contains(~String, ~String.eq, l, x) == lf : Bool},
  hu: {SEM.bind_rel(found, mode, x, v, lf, s) == R.eval_ok{u} : R.CypherEval<Scope()>},
  hb: {SEM.bind_go(rest, mode, u, x <> l) == R.eval_ok{out} : R.CypherEval<Scope()>},
  ih: BindsIH(mode, rest, x <> l)
) -> SV.Rule<SV.binds{s, mode, SEM.sb_rel{x, v} <> rest, l, out}>:
  match found:
    case None{}:
      SV.RelNew{s, mode, x, v, rest, l, out, hf, ih(ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, out, at_k(Scope(), Scope(), z => SEM.bind_go(rest, mode, z, x <> l), u, ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, out, Equal.sym(Scope(), ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, u, ok_inj(Scope(), ST.svar{x, Bool.pick(ST.SType, v, ST.st_list{ST.st_rel{}}, ST.st_rel{})} <> s, u, hu)), hb)), {==}}
    case Some{t}:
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

def path_sound(found: Maybe<&2, ST.SType>, +mode: SEM.SMode, +x: String, +s: Scope(), -rest: List<&2, SEM.SBind>, -l: List<&2, String>, -out: Scope(), -u: Scope(),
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

def binds_sound(items: List<&2, SEM.SBind>, +mode: SEM.SMode, +s: Scope(), +l: List<&2, String>, -out: Scope(), h: {SEM.bind_go(items, mode, s, l) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.binds{s, mode, items, l, out}>:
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

def where_sound(+s: Scope(), m: Maybe<&2, A.CypherExpr>, t: ST.SType, h: {SEM.where_check(s, m) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> SV.Where(s, m):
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

def deletes_sound(+s: Scope(), es: List<&2, A.CypherExpr>, t: ST.SType, h: {SEM.delete_check(s, es) == R.eval_ok{t} : R.CypherEval<ST.SType>}) -> SV.Rule<SV.deletes{s, es}>:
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
def one_sound(+s: Scope(), u: A.CypherUpdatingClause, +out: Scope(), nf: {is_foreach(u) == False{} : Bool}, h: {SEM.su_one(s, u) == R.eval_ok{out} : R.CypherEval<Scope()>}) -> SV.Rule<SV.update{s, u, out}>:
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

