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
