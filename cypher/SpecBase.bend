# Facts the proofs about Spec.bend share, none about Cypher's clauses: equality
# tests decide equality (numbers, characters, strings), Booleans and naturals,
# lists and their elements, and what a row gives a name.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./Formal.bend as F
import ./Spec.bend as S

# --- Propositions that are data --------------------------------------------------------
# A & B is a Type, so a hypothesis of that type is used once; these may be
# used any number of times.

type And<-A: Data, -B: Data> is Data:
  both{l: A, r: B}

type Alt<-A: Data, -B: Data> is Data:
  inl{x: A}
  inr{y: B}

def fst(-A: Data, -B: Data, h: And<A, B>) -> A:
  match h:
    case both{a, _}:
      a

def snd(-A: Data, -B: Data, h: And<A, B>) -> B:
  match h:
    case both{_, b}:
      b

# --- Booleans ---------------------------------------------------------------------------------

def only_false(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def no(h: {False{} == True{} : Bool}) -> Empty:
  %h : only_false(_)
  Unit{}

def no2(h: {True{} == False{} : Bool}) -> Empty:
  no(Equal.sym(Bool, True{}, False{}, h))

# a test that is both true and false
def clash(-b: Bool, t: {b == True{} : Bool}, f: {b == False{} : Bool}) -> Empty:
  no(Equal.trans(Bool, False{}, b, True{}, Equal.sym(Bool, b, False{}, f), t))

def and_l(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {a == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

def and_r(a: Bool, -b: Bool, h: {Bool.and(a, b) == True{} : Bool}) -> {b == True{} : Bool}:
  match a:
    case False{}:
      Empty.absurd({b == True{} : Bool}, no(h))
    case True{}:
      h

def and_i(a: Bool, -b: Bool, ha: {a == True{} : Bool}, hb: {b == True{} : Bool}) -> {Bool.and(a, b) == True{} : Bool}:
  match a:
    case False{}:
      ha
    case True{}:
      hb

def or_l(a: Bool, -b: Bool, h: {a == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case False{}:
      Empty.absurd({b == True{} : Bool}, no(h))
    case True{}:
      {==}

def or_r(a: Bool, -b: Bool, h: {b == True{} : Bool}) -> {Bool.or(a, b) == True{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      {==}

def or_e(a: Bool, -b: Bool, h: {Bool.or(a, b) == True{} : Bool}) -> Alt<{a == True{} : Bool}, {b == True{} : Bool}>:
  match a:
    case False{}:
      inr{h}
    case True{}:
      inl{{==}}

def or_fl(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      h

def or_fr(a: Bool, -b: Bool, h: {Bool.or(a, b) == False{} : Bool}) -> {b == False{} : Bool}:
  match a:
    case False{}:
      h
    case True{}:
      Empty.absurd({b == False{} : Bool}, no2(h))

def or_fi(a: Bool, -b: Bool, ha: {a == False{} : Bool}, hb: {b == False{} : Bool}) -> {Bool.or(a, b) == False{} : Bool}:
  match a:
    case False{}:
      hb
    case True{}:
      ha

def not_t(a: Bool, h: {Bool.not(a) == True{} : Bool}) -> {a == False{} : Bool}:
  match a:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, no(h))

def not_f(a: Bool, h: {a == False{} : Bool}) -> {Bool.not(a) == True{} : Bool}:
  %Equal.sym(Bool, a, False{}, h) : {Bool.not(_) == True{} : Bool}
  {==}

# a Boolean is one of the two, as data
def two(b: Bool) -> Alt<{b == True{} : Bool}, {b == False{} : Bool}>:
  match b:
    case False{}:
      inr{{==}}
    case True{}:
      inl{{==}}

# if a truth follows from another, its falsehood gives the other's
def contra(b: Bool, -c: Bool, f: {b == True{} : Bool} -> {c == True{} : Bool}, h: {c == False{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Empty.absurd({True{} == False{} : Bool}, clash(c, f({==}), h))

# --- Maybe, in equalities -----------------------------------------------------------------------

def or_else(-A: Data, m: Maybe<&2, A>, d: A) -> A:
  match m:
    case None{}:
      d
    case Some{x}:
      x

def some_inj(-A: Data, -x: A, -y: A, h: {Some{x} == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  Equal.cong(Maybe<&2, A>, A, m => or_else(A, m, x), Some{x}, Some{y}, h)

def is_some(-A: Data, m: Maybe<&2, A>) -> Bool:
  match m:
    case None{}:
      False{}
    case Some{_}:
      True{}

def none_some(-A: Data, -x: A, h: {None{} == Some{x} : Maybe<&2, A>}) -> Empty:
  no(Equal.cong(Maybe<&2, A>, Bool, m => is_some(A, m), None{}, Some{x}, h))

def some_none(-A: Data, -x: A, h: {Some{x} == None{} : Maybe<&2, A>}) -> Empty:
  none_some(A, x, Equal.sym(Maybe<&2, A>, Some{x}, None{}, h))

def some_of(-A: Data, -m: Maybe<&2, A>, -x: A, -y: A, a: {m == Some{x} : Maybe<&2, A>}, b: {m == Some{y} : Maybe<&2, A>}) -> {x == y : A}:
  some_inj(A, x, y, Equal.trans(Maybe<&2, A>, Some{x}, m, Some{y}, Equal.sym(Maybe<&2, A>, m, Some{x}, a), b))

# --- Numbers, characters and strings ------------------------------------------------------------------

def bits_eq(x: Bool, y: Bool, c: Cmp, h: {Cmp.is_eq(Word.cmp.fin(x, y, c)) == True{} : Bool}) -> And<{x == y : Bool}, {Cmp.is_eq(c) == True{} : Bool}>:
  match x y c:
    case False{} False{} EQ{}:
      both{{==}, {==}}
    case True{} True{} EQ{}:
      both{{==}, {==}}
    case False{} True{} EQ{}:
      Empty.absurd(And<{False{} == True{} : Bool}, {True{} == True{} : Bool}>, no(h))
    case True{} False{} EQ{}:
      Empty.absurd(And<{True{} == False{} : Bool}, {True{} == True{} : Bool}>, no(h))
    case +x +y LT{}:
      Empty.absurd(And<{x == y : Bool}, {False{} == True{} : Bool}>, no(h))
    case +x +y GT{}:
      Empty.absurd(And<{x == y : Bool}, {False{} == True{} : Bool}>, no(h))

def bits_refl(x: Bool) -> {Cmp.is_eq(Word.cmp.fin(x, x, EQ{})) == True{} : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

def is_eq_c(c: Cmp, h: {Cmp.is_eq(c) == True{} : Bool}) -> {c == EQ{} : Cmp}:
  match c:
    case EQ{}:
      {==}
    case LT{}:
      Empty.absurd({LT{} == EQ{} : Cmp}, no(h))
    case GT{}:
      Empty.absurd({GT{} == EQ{} : Cmp}, no(h))

def word_con(+p: Nat, -x: Bool, -y: Bool, -a: Word(p), -b: Word(p), hx: {x == y : Bool}, ht: {a == b : Word(p)}) -> {WCon{x, a} == WCon{y, b} : Word(1n+p)}:
  %hx : {WCon{x, a} == WCon{_, b} : Word(1n+p)}
  %ht : {WCon{x, a} == WCon{x, _} : Word(1n+p)}
  {==}

def word_eq(+n: Nat, +a: Word(n), +b: Word(n), h: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+p:
      match a b:
        case WCon{x, s} WCon{y, t}:
          +e = bits_eq(x, y, Word.cmp(p, s, t), h)
          word_con(p, x, y, s, t, fst({x == y : Bool}, {Cmp.is_eq(Word.cmp(p, s, t)) == True{} : Bool}, e), word_eq(p, s, t, snd({x == y : Bool}, {Cmp.is_eq(Word.cmp(p, s, t)) == True{} : Bool}, e)))

def word_refl(+n: Nat, +a: Word(n)) -> {Cmp.is_eq(Word.cmp(n, a, a)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+p:
      match a:
        case WCon{x, s}:
          %Equal.sym(Cmp, Word.cmp(p, s, s), EQ{}, is_eq_c(Word.cmp(p, s, s), word_refl(p, s))) : {Cmp.is_eq(Word.cmp.fin(x, x, _)) == True{} : Bool}
          bits_refl(x)

def u32_eq(a: U32, b: U32, h: {U32.is_eq(a, b) == True{} : Bool}) -> {a == b : U32}:
  match a b:
    case U32{x} U32{y}:
      Equal.cong(Word(32n), U32, w => U32{w}, x, y, word_eq(32n, x, y, h))

def u32_refl(a: U32) -> {U32.is_eq(a, a) == True{} : Bool}:
  match a:
    case U32{x}:
      word_refl(32n, x)

def char_eq(a: Char, b: Char, h: {Char.is_eq(a, b) == True{} : Bool}) -> {a == b : Char}:
  match a b:
    case Chr{x} Chr{y}:
      Equal.cong(U32, Char, w => Chr{w}, x, y, u32_eq(x, y, h))

def char_refl(a: Char) -> {Char.is_eq(a, a) == True{} : Bool}:
  match a:
    case Chr{x}:
      u32_refl(x)

def scon(-x: Char, -y: Char, -s: String, -t: String, hx: {x == y : Char}, ht: {s == t : String}) -> {SCon{x, s} == SCon{y, t} : String}:
  %hx : {SCon{x, s} == SCon{_, t} : String}
  %ht : {SCon{x, s} == SCon{x, _} : String}
  {==}

def heads(-s: String, -t: String, b: Bool, h: {String.eq.go(s, t, b) == True{} : Bool}) -> And<{b == True{} : Bool}, {String.eq(s, t) == True{} : Bool}>:
  match b:
    case False{}:
      Empty.absurd(And<{False{} == True{} : Bool}, {String.eq(s, t) == True{} : Bool}>, no(h))
    case True{}:
      both{{==}, h}

# String.eq is equality
def str_eq(+a: String, +b: String, h: {String.eq(a, b) == True{} : Bool}) -> {a == b : String}:
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{x, s}:
      Empty.absurd({SNil{} == SCon{x, s} : String}, no(h))
    case SCon{x, s} SNil{}:
      Empty.absurd({SCon{x, s} == SNil{} : String}, no(h))
    case SCon{x, s} SCon{y, t}:
      +e = heads(s, t, Char.is_eq(x, y), h)
      scon(x, y, s, t, char_eq(x, y, fst({Char.is_eq(x, y) == True{} : Bool}, {String.eq(s, t) == True{} : Bool}, e)), str_eq(s, t, snd({Char.is_eq(x, y) == True{} : Bool}, {String.eq(s, t) == True{} : Bool}, e)))

def str_refl(+a: String) -> {String.eq(a, a) == True{} : Bool}:
  match a:
    case SNil{}:
      {==}
    case SCon{x, s}:
      %Equal.sym(Bool, Char.is_eq(x, x), True{}, char_refl(x)) : {String.eq.go(s, s, _) == True{} : Bool}
      str_refl(s)

def str_is(+a: String, -b: String, h: {a == b : String}) -> {String.eq(a, b) == True{} : Bool}:
  %h : {String.eq(a, _) == True{} : Bool}
  str_refl(a)

def str_sym(+a: String, +b: String, h: {String.eq(a, b) == True{} : Bool}) -> {String.eq(b, a) == True{} : Bool}:
  str_is(b, a, Equal.sym(String, a, b, str_eq(a, b, h)))

def str_symf(+a: String, +b: String, h: {String.eq(a, b) == False{} : Bool}) -> {String.eq(b, a) == False{} : Bool}:
  contra(String.eq(b, a), String.eq(a, b), t => str_sym(b, a, t), h)

# --- Lists: an element, no element twice ---------------------------------------------------------

# S.In, as data
def DIn(-T: Data, +x: T, xs: List<&2, T>) -> Data:
  match xs:
    case Nil{}:
      Empty
    case +y <> rest:
      Alt<{x == y : T}, DIn(T, x, rest)>

def in_of(-T: Data, -x: T, xs: List<&2, T>, h: S.In(T, x, xs)) -> DIn(T, x, xs):
  match xs h:
    case Nil{} _:
      h
    case y <> rest Inl{e}:
      inl{e}
    case y <> rest Inr{m}:
      inr{in_of(T, x, rest, m)}

def in_to(-T: Data, -x: T, xs: List<&2, T>, h: DIn(T, x, xs)) -> S.In(T, x, xs):
  match xs h:
    case Nil{} _:
      h
    case y <> rest inl{e}:
      Inl{e}
    case y <> rest inr{m}:
      Inr{in_to(T, x, rest, m)}

def in_app_l(-T: Data, -x: T, xs: List<&2, T>, -ys: List<&2, T>, h: DIn(T, x, xs)) -> DIn(T, x, List.append(&2, T, xs, ys)):
  match xs h:
    case Nil{} _:
      Empty.absurd(DIn(T, x, ys), h)
    case y <> rest inl{e}:
      inl{e}
    case y <> rest inr{m}:
      inr{in_app_l(T, x, rest, ys, m)}

def in_app_r(-T: Data, -x: T, xs: List<&2, T>, -ys: List<&2, T>, h: DIn(T, x, ys)) -> DIn(T, x, List.append(&2, T, xs, ys)):
  match xs:
    case Nil{}:
      h
    case y <> rest:
      inr{in_app_r(T, x, rest, ys, h)}

def alt_in(-T: Data, -x: T, -y: T, -xs: List<&2, T>, -B: Data, h: Alt<DIn(T, x, xs), B>) -> Alt<DIn(T, x, y <> xs), B>:
  match h:
    case inl{m}:
      inl{inr{m}}
    case inr{b}:
      inr{b}

def in_app_e(-T: Data, -x: T, xs: List<&2, T>, -ys: List<&2, T>, h: DIn(T, x, List.append(&2, T, xs, ys))) -> Alt<DIn(T, x, xs), DIn(T, x, ys)>:
  match xs h:
    case Nil{} _:
      inr{h}
    case y <> rest inl{e}:
      inl{inl{e}}
    case y <> rest inr{m}:
      alt_in(T, x, y, rest, DIn(T, x, ys), in_app_e(T, x, rest, ys, m))

# --- Names: S.has_label, S.labels_in --------------------------------------------------------------

def label_in.go(+x: String, +y: String, +rest: List<&2, String>, h: Alt<{String.eq(x, y) == True{} : Bool}, {S.has_label(x, rest) == True{} : Bool}>, ih: {S.has_label(x, rest) == True{} : Bool} -> DIn(String, x, rest)) -> DIn(String, x, y <> rest):
  match h:
    case inl{e}:
      inl{str_eq(x, y, e)}
    case inr{m}:
      inr{ih(m)}

def label_in(+x: String, xs: List<&2, String>, h: {S.has_label(x, xs) == True{} : Bool}) -> DIn(String, x, xs):
  match xs:
    case Nil{}:
      no(h)
    case +y <> +rest:
      label_in.go(x, y, rest, or_e(String.eq(x, y), S.has_label(x, rest), h), m => label_in(x, rest, m))

def has_tail(+x: String, +y: String, +ys: List<&2, String>, h: {S.has_label(x, ys) == True{} : Bool}) -> {S.has_label(x, y <> ys) == True{} : Bool}:
  or_r(String.eq(x, y), S.has_label(x, ys), h)

def has_app_l.go(+x: String, +y: String, +rest: List<&2, String>, +ys: List<&2, String>, h: Alt<{String.eq(x, y) == True{} : Bool}, {S.has_label(x, rest) == True{} : Bool}>, ih: {S.has_label(x, rest) == True{} : Bool} -> {S.has_label(x, List.append(&2, String, rest, ys)) == True{} : Bool}) -> {S.has_label(x, List.append(&2, String, y <> rest, ys)) == True{} : Bool}:
  match h:
    case inl{e}:
      or_l(String.eq(x, y), S.has_label(x, List.append(&2, String, rest, ys)), e)
    case inr{m}:
      or_r(String.eq(x, y), S.has_label(x, List.append(&2, String, rest, ys)), ih(m))

def has_app_l(+x: String, xs: List<&2, String>, +ys: List<&2, String>, h: {S.has_label(x, xs) == True{} : Bool}) -> {S.has_label(x, List.append(&2, String, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({S.has_label(x, ys) == True{} : Bool}, no(h))
    case +y <> +rest:
      has_app_l.go(x, y, rest, ys, or_e(String.eq(x, y), S.has_label(x, rest), h), m => has_app_l(x, rest, ys, m))

def has_app_r(+x: String, xs: List<&2, String>, +ys: List<&2, String>, h: {S.has_label(x, ys) == True{} : Bool}) -> {S.has_label(x, List.append(&2, String, xs, ys)) == True{} : Bool}:
  match xs:
    case Nil{}:
      h
    case +y <> +rest:
      or_r(String.eq(x, y), S.has_label(x, List.append(&2, String, rest, ys)), has_app_r(x, rest, ys, h))

# x is in ys, if it is in xs and all of xs are
def has_sub.go(+x: String, +y: String, +rest: List<&2, String>, +ys: List<&2, String>, h: Alt<{String.eq(x, y) == True{} : Bool}, {S.has_label(x, rest) == True{} : Bool}>, hy: {S.has_label(y, ys) == True{} : Bool}, ih: {S.has_label(x, rest) == True{} : Bool} -> {S.has_label(x, ys) == True{} : Bool}) -> {S.has_label(x, ys) == True{} : Bool}:
  match h:
    case inl{e}:
      %Equal.sym(String, x, y, str_eq(x, y, e)) : {S.has_label(_, ys) == True{} : Bool}
      hy
    case inr{m}:
      ih(m)

def has_sub(+x: String, xs: List<&2, String>, +ys: List<&2, String>, h: {S.has_label(x, xs) == True{} : Bool}, +s: {S.labels_in(xs, ys) == True{} : Bool}) -> {S.has_label(x, ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      Empty.absurd({S.has_label(x, ys) == True{} : Bool}, no(h))
    case +y <> +rest:
      has_sub.go(x, y, rest, ys, or_e(String.eq(x, y), S.has_label(x, rest), h), and_l(S.has_label(y, ys), S.labels_in(rest, ys), s), m => has_sub(x, rest, ys, m, and_r(S.has_label(y, ys), S.labels_in(rest, ys), s)))

# labels_in(xs, ys) where ys has xs and more
def all_tail(xs: List<&2, String>, +y: String, +ys: List<&2, String>, +h: {S.labels_in(xs, ys) == True{} : Bool}) -> {S.labels_in(xs, y <> ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      and_i(S.has_label(x, y <> ys), S.labels_in(rest, y <> ys), has_tail(x, y, ys, and_l(S.has_label(x, ys), S.labels_in(rest, ys), h)), all_tail(rest, y, ys, and_r(S.has_label(x, ys), S.labels_in(rest, ys), h)))

def all_self(xs: List<&2, String>) -> {S.labels_in(xs, xs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      and_i(S.has_label(x, x <> rest), S.labels_in(rest, x <> rest), or_l(String.eq(x, x), S.has_label(x, rest), str_refl(x)), all_tail(rest, x, rest, all_self(rest)))

def all_trans(xs: List<&2, String>, +ys: List<&2, String>, +zs: List<&2, String>, +h: {S.labels_in(xs, ys) == True{} : Bool}, +g: {S.labels_in(ys, zs) == True{} : Bool}) -> {S.labels_in(xs, zs) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      and_i(S.has_label(x, zs), S.labels_in(rest, zs), has_sub(x, ys, zs, and_l(S.has_label(x, ys), S.labels_in(rest, ys), h), g), all_trans(rest, ys, zs, and_r(S.has_label(x, ys), S.labels_in(rest, ys), h), g))

def all_app_l(xs: List<&2, String>, +ys: List<&2, String>, +zs: List<&2, String>, +h: {S.labels_in(xs, ys) == True{} : Bool}) -> {S.labels_in(xs, List.append(&2, String, ys, zs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      and_i(S.has_label(x, List.append(&2, String, ys, zs)), S.labels_in(rest, List.append(&2, String, ys, zs)), has_app_l(x, ys, zs, and_l(S.has_label(x, ys), S.labels_in(rest, ys), h)), all_app_l(rest, ys, zs, and_r(S.has_label(x, ys), S.labels_in(rest, ys), h)))

def all_app_r(xs: List<&2, String>, +ys: List<&2, String>, +zs: List<&2, String>, +h: {S.labels_in(xs, zs) == True{} : Bool}) -> {S.labels_in(xs, List.append(&2, String, ys, zs)) == True{} : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +x <> +rest:
      and_i(S.has_label(x, List.append(&2, String, ys, zs)), S.labels_in(rest, List.append(&2, String, ys, zs)), has_app_r(x, ys, zs, and_l(S.has_label(x, zs), S.labels_in(rest, zs), h)), all_app_r(rest, ys, zs, and_r(S.has_label(x, zs), S.labels_in(rest, zs), h)))

# both halves of a list of names are in ys
def all_app(xs: List<&2, String>, +zs: List<&2, String>, +ys: List<&2, String>, +h: {S.labels_in(xs, ys) == True{} : Bool}, g: {S.labels_in(zs, ys) == True{} : Bool}) -> {S.labels_in(List.append(&2, String, xs, zs), ys) == True{} : Bool}:
  match xs:
    case Nil{}:
      g
    case +x <> +rest:
      and_i(S.has_label(x, ys), S.labels_in(List.append(&2, String, rest, zs), ys), and_l(S.has_label(x, ys), S.labels_in(rest, ys), h), all_app(rest, zs, ys, and_r(S.has_label(x, ys), S.labels_in(rest, ys), h), g))

# the runtime's membership test is S.has_label
def member_is.go(+x: String, +rest: List<&2, String>, c: Bool, h: {R.runtime_list_member(String, String.eq, x, rest) == S.has_label(x, rest) : Bool}) -> {Bool.pick(Bool, c, True{}, R.runtime_list_member(String, String.eq, x, rest)) == Bool.or(c, S.has_label(x, rest)) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      h

def member_is(+x: String, xs: List<&2, String>) -> {R.runtime_list_member(String, String.eq, x, xs) == S.has_label(x, xs) : Bool}:
  match xs:
    case Nil{}:
      {==}
    case +y <> +rest:
      member_is.go(x, rest, String.eq(x, y), member_is(x, rest))

# --- Rows -------------------------------------------------------------------------------------------

def get_is(+a: String, r: S.Row()) -> {R.env_get(a, r) == F.record_get(a, r) : Maybe<&2, A.CypherValue>}:
  match r:
    case Nil{}:
      {==}
    case R.cypher_binding{+k, +v} <> +rest:
      %get_is(a, rest) : {Bool.pick(Maybe<&2, A.CypherValue>, String.eq(a, k), Some{v}, R.env_get(a, rest)) == Bool.pick(Maybe<&2, A.CypherValue>, String.eq(a, k), Some{v}, _) : Maybe<&2, A.CypherValue>}
      {==}

# the rows give each of the names the same value (S.Same, as data)
def Agree(ks: List<&2, String>, +a: S.Row(), +b: S.Row()) -> Data:
  match ks:
    case Nil{}:
      Unit
    case +k <> rest:
      And<{F.record_get(k, a) == F.record_get(k, b) : Maybe<&2, A.CypherValue>}, Agree(rest, a, b)>

def same_of(ks: List<&2, String>, -a: S.Row(), -b: S.Row(), h: S.Same(ks, a, b)) -> Agree(ks, a, b):
  match ks h:
    case Nil{} _:
      Unit{}
    case k <> rest Tuple{e, m}:
      both{e, same_of(rest, a, b, m)}

def same_to(ks: List<&2, String>, -a: S.Row(), -b: S.Row(), h: Agree(ks, a, b)) -> S.Same(ks, a, b):
  match ks h:
    case Nil{} _:
      Unit{}
    case k <> rest both{e, m}:
      (e, same_to(rest, a, b, m))

def agree_at.go(+k: String, +x: String, +rest: List<&2, String>, +a: S.Row(), +b: S.Row(), h: Alt<{String.eq(k, x) == True{} : Bool}, {S.has_label(k, rest) == True{} : Bool}>, e: {F.record_get(x, a) == F.record_get(x, b) : Maybe<&2, A.CypherValue>}, ih: {S.has_label(k, rest) == True{} : Bool} -> {F.record_get(k, a) == F.record_get(k, b) : Maybe<&2, A.CypherValue>}) -> {F.record_get(k, a) == F.record_get(k, b) : Maybe<&2, A.CypherValue>}:
  match h:
    case inl{q}:
      %Equal.sym(String, k, x, str_eq(k, x, q)) : {F.record_get(_, a) == F.record_get(_, b) : Maybe<&2, A.CypherValue>}
      e
    case inr{m}:
      ih(m)

def agree_at(+k: String, ks: List<&2, String>, +a: S.Row(), +b: S.Row(), h: Agree(ks, a, b), hk: {S.has_label(k, ks) == True{} : Bool}) -> {F.record_get(k, a) == F.record_get(k, b) : Maybe<&2, A.CypherValue>}:
  match ks h:
    case Nil{} _:
      Empty.absurd({F.record_get(k, a) == F.record_get(k, b) : Maybe<&2, A.CypherValue>}, no(hk))
    case +x <> +rest both{e, m}:
      agree_at.go(k, x, rest, a, b, or_e(String.eq(k, x), S.has_label(k, rest), hk), e, q => agree_at(k, rest, a, b, m, q))

def agree_self(ks: List<&2, String>, +a: S.Row()) -> Agree(ks, a, a):
  match ks:
    case Nil{}:
      Unit{}
    case k <> rest:
      both{{==}, agree_self(rest, a)}

# a name is in dom(u) where u gives it a value
def dom_is.go(+k: String, -v: A.CypherValue, +rest: S.Row(), c: Bool, h: {S.has_label(k, S.dom(rest)) == is_some(A.CypherValue, F.record_get(k, rest)) : Bool}) -> {Bool.or(c, S.has_label(k, S.dom(rest))) == is_some(A.CypherValue, Bool.pick(Maybe<&2, A.CypherValue>, c, Some{v}, F.record_get(k, rest))) : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      h

def dom_is(+k: String, r: S.Row()) -> {S.has_label(k, S.dom(r)) == is_some(A.CypherValue, F.record_get(k, r)) : Bool}:
  match r:
    case Nil{}:
      {==}
    case R.cypher_binding{+x, v} <> +rest:
      dom_is.go(k, v, rest, String.eq(k, x), dom_is(k, rest))

def dom_some(+k: String, +r: S.Row(), -v: A.CypherValue, h: {F.record_get(k, r) == Some{v} : Maybe<&2, A.CypherValue>}) -> {S.has_label(k, S.dom(r)) == True{} : Bool}:
  %h : {S.has_label(k, S.dom(r)) == is_some(A.CypherValue, _) : Bool}
  dom_is(k, r)

def is_some_f(m: Maybe<&2, A.CypherValue>, h: {is_some(A.CypherValue, m) == False{} : Bool}) -> {m == None{} : Maybe<&2, A.CypherValue>}:
  match m:
    case None{}:
      {==}
    case Some{v}:
      Empty.absurd({Some{v} == None{} : Maybe<&2, A.CypherValue>}, no2(h))

def dom_none(+k: String, +r: S.Row(), h: {S.has_label(k, S.dom(r)) == False{} : Bool}) -> {F.record_get(k, r) == None{} : Maybe<&2, A.CypherValue>}:
  is_some_f(F.record_get(k, r), Equal.trans(Bool, is_some(A.CypherValue, F.record_get(k, r)), S.has_label(k, S.dom(r)), False{}, Equal.sym(Bool, S.has_label(k, S.dom(r)), is_some(A.CypherValue, F.record_get(k, r)), dom_is(k, r)), h))

# --- A name put in a row that has no such name -----------------------------------------------------------

def put_get.go(+n: String, +v: A.CypherValue, +k: String, +w: A.CypherValue, +rest: S.Row(), c: Bool, hc: {String.eq(n, k) == c : Bool}, ih: {F.record_get(n, R.env_set_go(n, v, rest)) == Some{v} : Maybe<&2, A.CypherValue>}) -> {F.record_get(n, Bool.pick(S.Row(), c, R.cypher_binding{n, v} <> rest, R.cypher_binding{k, w} <> R.env_set_go(n, v, rest))) == Some{v} : Maybe<&2, A.CypherValue>}:
  match c:
    case True{}:
      %Equal.sym(Bool, String.eq(n, n), True{}, str_refl(n)) : {Bool.pick(Maybe<&2, A.CypherValue>, _, Some{v}, F.record_get(n, rest)) == Some{v} : Maybe<&2, A.CypherValue>}
      {==}
    case False{}:
      %Equal.sym(Bool, String.eq(n, k), False{}, hc) : {Bool.pick(Maybe<&2, A.CypherValue>, _, Some{w}, F.record_get(n, R.env_set_go(n, v, rest))) == Some{v} : Maybe<&2, A.CypherValue>}
      ih

def put_get(+n: String, +v: A.CypherValue, r: S.Row()) -> {F.record_get(n, R.env_set_go(n, v, r)) == Some{v} : Maybe<&2, A.CypherValue>}:
  match r:
    case Nil{}:
      %Equal.sym(Bool, String.eq(n, n), True{}, str_refl(n)) : {Bool.pick(Maybe<&2, A.CypherValue>, _, Some{v}, None{}) == Some{v} : Maybe<&2, A.CypherValue>}
      {==}
    case R.cypher_binding{+k, +w} <> +rest:
      put_get.go(n, v, k, w, rest, String.eq(n, k), {==}, put_get(n, v, rest))

def put_other.go(+a: String, +n: String, +v: A.CypherValue, +k: String, +w: A.CypherValue, +rest: S.Row(), +ha: {String.eq(a, n) == False{} : Bool}, c: Bool, hc: {String.eq(n, k) == c : Bool}, ih: {F.record_get(a, R.env_set_go(n, v, rest)) == F.record_get(a, rest) : Maybe<&2, A.CypherValue>}) -> {F.record_get(a, Bool.pick(S.Row(), c, R.cypher_binding{n, v} <> rest, R.cypher_binding{k, w} <> R.env_set_go(n, v, rest))) == F.record_get(a, R.cypher_binding{k, w} <> rest) : Maybe<&2, A.CypherValue>}:
  match c:
    case True{}:
      %str_eq(n, k, hc) : {Bool.pick(Maybe<&2, A.CypherValue>, String.eq(a, n), Some{v}, F.record_get(a, rest)) == Bool.pick(Maybe<&2, A.CypherValue>, String.eq(a, _), Some{w}, F.record_get(a, rest)) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Bool, String.eq(a, n), False{}, ha) : {Bool.pick(Maybe<&2, A.CypherValue>, _, Some{v}, F.record_get(a, rest)) == Bool.pick(Maybe<&2, A.CypherValue>, _, Some{w}, F.record_get(a, rest)) : Maybe<&2, A.CypherValue>}
      {==}
    case False{}:
      %Equal.sym(Maybe<&2, A.CypherValue>, F.record_get(a, R.env_set_go(n, v, rest)), F.record_get(a, rest), ih) : {Bool.pick(Maybe<&2, A.CypherValue>, String.eq(a, k), Some{w}, _) == Bool.pick(Maybe<&2, A.CypherValue>, String.eq(a, k), Some{w}, F.record_get(a, rest)) : Maybe<&2, A.CypherValue>}
      {==}

def put_other(+a: String, +n: String, +v: A.CypherValue, r: S.Row(), +ha: {String.eq(a, n) == False{} : Bool}) -> {F.record_get(a, R.env_set_go(n, v, r)) == F.record_get(a, r) : Maybe<&2, A.CypherValue>}:
  match r:
    case Nil{}:
      %Equal.sym(Bool, String.eq(a, n), False{}, ha) : {Bool.pick(Maybe<&2, A.CypherValue>, _, Some{v}, None{}) == None{} : Maybe<&2, A.CypherValue>}
      {==}
    case R.cypher_binding{+k, +w} <> +rest:
      put_other.go(a, n, v, k, w, rest, ha, String.eq(n, k), {==}, put_other(a, n, v, rest, ha))

# dom(u) with n, where u lacks n
def put_dom.go(+n: String, +v: A.CypherValue, +k: String, +w: A.CypherValue, +rest: S.Row(), c: Bool, hc: {c == False{} : Bool}, ih: {S.dom(R.env_set_go(n, v, rest)) == List.append(&2, String, S.dom(rest), [n]) : List<&2, String>}) -> {S.dom(Bool.pick(S.Row(), c, R.cypher_binding{n, v} <> rest, R.cypher_binding{k, w} <> R.env_set_go(n, v, rest))) == k <> List.append(&2, String, S.dom(rest), [n]) : List<&2, String>}:
  match c:
    case True{}:
      Empty.absurd({S.dom(R.cypher_binding{n, v} <> rest) == k <> List.append(&2, String, S.dom(rest), [n]) : List<&2, String>}, no2(hc))
    case False{}:
      Equal.cong(List<&2, String>, List<&2, String>, x => k <> x, S.dom(R.env_set_go(n, v, rest)), List.append(&2, String, S.dom(rest), [n]), ih)

def put_dom(+n: String, +v: A.CypherValue, r: S.Row(), +h: {S.has_label(n, S.dom(r)) == False{} : Bool}) -> {S.dom(R.env_set_go(n, v, r)) == List.append(&2, String, S.dom(r), [n]) : List<&2, String>}:
  match r:
    case Nil{}:
      {==}
    case R.cypher_binding{+k, +w} <> +rest:
      put_dom.go(n, v, k, w, rest, String.eq(n, k), or_fl(String.eq(n, k), S.has_label(n, S.dom(rest)), h), put_dom(n, v, rest, or_fr(String.eq(n, k), S.has_label(n, S.dom(rest)), h)))

def not_n.go(-k: String, -n: String, -ds: List<&2, String>, e: {k == n : String}, hk: {S.has_label(k, ds) == True{} : Bool}) -> {S.has_label(n, ds) == True{} : Bool}:
  %e : {S.has_label(_, ds) == True{} : Bool}
  hk

# a name of the row is not n, which it lacks
def not_n(+k: String, +n: String, +ds: List<&2, String>, hk: {S.has_label(k, ds) == True{} : Bool}, hn: {S.has_label(n, ds) == False{} : Bool}) -> {String.eq(k, n) == False{} : Bool}:
  contra(String.eq(k, n), S.has_label(n, ds), e => not_n.go(k, n, ds, str_eq(k, n, e), hk), hn)

def put_has(+k: String, +n: String, +v: A.CypherValue, +u: S.Row(), +hn: {String.eq(k, n) == False{} : Bool}) -> {S.has_label(k, S.dom(R.env_set_go(n, v, u))) == S.has_label(k, S.dom(u)) : Bool}:
  %Equal.sym(Bool, S.has_label(k, S.dom(R.env_set_go(n, v, u))), is_some(A.CypherValue, F.record_get(k, R.env_set_go(n, v, u))), dom_is(k, R.env_set_go(n, v, u))) : {_ == S.has_label(k, S.dom(u)) : Bool}
  %Equal.sym(Bool, S.has_label(k, S.dom(u)), is_some(A.CypherValue, F.record_get(k, u)), dom_is(k, u)) : {is_some(A.CypherValue, F.record_get(k, R.env_set_go(n, v, u))) == _ : Bool}
  Equal.cong(Maybe<&2, A.CypherValue>, Bool, m => is_some(A.CypherValue, m), F.record_get(k, R.env_set_go(n, v, u)), F.record_get(k, u), put_other(k, n, v, u, hn))

def put_back.at(+k: String, +n: String, +v: A.CypherValue, +u: S.Row(), +r: S.Row(), +hn: {S.has_label(n, S.dom(u)) == False{} : Bool}, +hk: {S.has_label(k, S.dom(u)) == True{} : Bool}, h: Agree(S.dom(R.env_set_go(n, v, u)), R.env_set_go(n, v, u), r)) -> {F.record_get(k, u) == F.record_get(k, r) : Maybe<&2, A.CypherValue>}:
  %put_other(k, n, v, u, not_n(k, n, S.dom(u), hk, hn)) : {_ == F.record_get(k, r) : Maybe<&2, A.CypherValue>}
  agree_at(k, S.dom(R.env_set_go(n, v, u)), R.env_set_go(n, v, u), r, h, Equal.trans(Bool, S.has_label(k, S.dom(R.env_set_go(n, v, u))), S.has_label(k, S.dom(u)), True{}, put_has(k, n, v, u, not_n(k, n, S.dom(u), hk, hn)), hk))

# what agrees with the row after the put agrees with it before
def put_back(ks: List<&2, String>, +n: String, +v: A.CypherValue, +u: S.Row(), +r: S.Row(), +hn: {S.has_label(n, S.dom(u)) == False{} : Bool}, +hk: {S.labels_in(ks, S.dom(u)) == True{} : Bool}, +h: Agree(S.dom(R.env_set_go(n, v, u)), R.env_set_go(n, v, u), r)) -> Agree(ks, u, r):
  match ks:
    case Nil{}:
      Unit{}
    case +k <> +rest:
      both{
        put_back.at(k, n, v, u, r, hn, and_l(S.has_label(k, S.dom(u)), S.labels_in(rest, S.dom(u)), hk), h),
        put_back(rest, n, v, u, r, hn, and_r(S.has_label(k, S.dom(u)), S.labels_in(rest, S.dom(u)), hk), h)
      }

def put_on.at(+k: String, +n: String, +v: A.CypherValue, +u: S.Row(), +r: S.Row(), c: Alt<{String.eq(k, n) == True{} : Bool}, {String.eq(k, n) == False{} : Bool}>, hk: {S.has_label(k, S.dom(R.env_set_go(n, v, u))) == True{} : Bool}, h: Agree(S.dom(u), u, r), hr: {F.record_get(n, r) == Some{v} : Maybe<&2, A.CypherValue>}) -> {F.record_get(k, R.env_set_go(n, v, u)) == F.record_get(k, r) : Maybe<&2, A.CypherValue>}:
  match c:
    case inl{e}:
      %Equal.sym(String, k, n, str_eq(k, n, e)) : {F.record_get(_, R.env_set_go(n, v, u)) == F.record_get(_, r) : Maybe<&2, A.CypherValue>}
      %Equal.sym(Maybe<&2, A.CypherValue>, F.record_get(n, r), Some{v}, hr) : {F.record_get(n, R.env_set_go(n, v, u)) == _ : Maybe<&2, A.CypherValue>}
      put_get(n, v, u)
    case inr{+e}:
      %Equal.sym(Maybe<&2, A.CypherValue>, F.record_get(k, R.env_set_go(n, v, u)), F.record_get(k, u), put_other(k, n, v, u, e)) : {_ == F.record_get(k, r) : Maybe<&2, A.CypherValue>}
      agree_at(k, S.dom(u), u, r, h, Equal.trans(Bool, S.has_label(k, S.dom(u)), S.has_label(k, S.dom(R.env_set_go(n, v, u))), True{}, Equal.sym(Bool, S.has_label(k, S.dom(R.env_set_go(n, v, u))), S.has_label(k, S.dom(u)), put_has(k, n, v, u, e)), hk))

# what agrees with the row before and has v for n agrees with it after
def put_on(ks: List<&2, String>, +n: String, +v: A.CypherValue, +u: S.Row(), +r: S.Row(), +hk: {S.labels_in(ks, S.dom(R.env_set_go(n, v, u))) == True{} : Bool}, +h: Agree(S.dom(u), u, r), +hr: {F.record_get(n, r) == Some{v} : Maybe<&2, A.CypherValue>}) -> Agree(ks, R.env_set_go(n, v, u), r):
  match ks:
    case Nil{}:
      Unit{}
    case +k <> +rest:
      both{
        put_on.at(k, n, v, u, r, two(String.eq(k, n)), and_l(S.has_label(k, S.dom(R.env_set_go(n, v, u))), S.labels_in(rest, S.dom(R.env_set_go(n, v, u))), hk), h, hr),
        put_on(rest, n, v, u, r, and_r(S.has_label(k, S.dom(R.env_set_go(n, v, u))), S.labels_in(rest, S.dom(R.env_set_go(n, v, u))), hk), h, hr)
      }

# every element of xs is in ys
def NIn(-T: Data, xs: List<&2, T>, +ys: List<&2, T>) -> Data:
  match xs:
    case Nil{}:
      Unit
    case +x <> rest:
      And<DIn(T, x, ys), NIn(T, rest, ys)>

def nin_tail(-T: Data, xs: List<&2, T>, -y: T, -ys: List<&2, T>, h: NIn(T, xs, ys)) -> NIn(T, xs, y <> ys):
  match xs h:
    case Nil{} _:
      Unit{}
    case x <> rest both{a, b}:
      both{inr{a}, nin_tail(T, rest, y, ys, b)}

def nin_self(-T: Data, xs: List<&2, T>) -> NIn(T, xs, xs):
  match xs:
    case Nil{}:
      Unit{}
    case +x <> +rest:
      both{inl{{==}}, nin_tail(T, rest, x, rest, nin_self(T, rest))}
