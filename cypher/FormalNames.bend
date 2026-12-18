# Two strings that String.eq finds equal are the same string: a name tested
# against a function's name in the evaluator's table is that name. By
# induction on the words of the characters (Char.is_eq is U32.is_eq).
import Base

def CmpDisc(P: Type, c: Cmp) -> Type:
  match c:
    case EQ{}:
      P
    case _:
      Unit

def BoolDisc(P: Type, b: Bool) -> Type:
  match b:
    case True{}:
      P
    case False{}:
      Unit

def no_false(P: Type, e: {False{} == True{} : Bool}) -> P:
  %e : BoolDisc(P, _)
  Unit{}

# the last bits compared equal, and the rest of the words did
def fin_head(t: Cmp, a: Bool, b: Bool, e: {Cmp.is_eq(Word.cmp.fin(a, b, t)) == True{} : Bool}) -> {a == b : Bool}:
  match t a b:
    case EQ{} False{} False{}:
      {==}
    case EQ{} True{} True{}:
      {==}
    case EQ{} False{} True{}:
      no_false({False{} == True{} : Bool}, e)
    case EQ{} True{} False{}:
      no_false({True{} == False{} : Bool}, e)
    case LT{} _ _:
      no_false({a == b : Bool}, e)
    case GT{} _ _:
      no_false({a == b : Bool}, e)

def fin_tail(t: Cmp, a: Bool, b: Bool, e: {Cmp.is_eq(Word.cmp.fin(a, b, t)) == True{} : Bool}) -> {Cmp.is_eq(t) == True{} : Bool}:
  match t:
    case EQ{}:
      {==}
    case LT{}:
      no_false({False{} == True{} : Bool}, e)
    case GT{}:
      no_false({False{} == True{} : Bool}, e)

def word_step(-p: Nat, +x: Bool, +xs: Word(p), +y: Bool, +ys: Word(p), hx: {x == y : Bool}, hr: {xs == ys : Word(p)}) -> {WCon{x, xs} == WCon{y, ys} : Word(1n+p)}:
  %hx : {WCon{x, xs} == WCon{_, ys} : Word(1n+p)}
  %hr : {WCon{x, xs} == WCon{x, _} : Word(1n+p)}
  {==}

def word_eq(n: Nat, a: Word(n), b: Word(n), +e: {Cmp.is_eq(Word.cmp(n, a, b)) == True{} : Bool}) -> {a == b : Word(n)}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +xs} WCon{+y, +ys}:
          word_step(p, x, xs, y, ys, fin_head(Word.cmp(p, xs, ys), x, y, e), word_eq(p, xs, ys, fin_tail(Word.cmp(p, xs, ys), x, y, e)))

def char_eq(a: Char, b: Char, e: {Char.is_eq(a, b) == True{} : Bool}) -> {a == b : Char}:
  match a b:
    case Chr{U32{x}} Chr{U32{y}}:
      %word_eq(32n, x, y, e) : {Chr{U32{x}} == Chr{U32{_}} : Char}
      {==}

def go_head(c: Bool, -a: String, -b: String, e: {String.eq.go(a, b, c) == True{} : Bool}) -> {c == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      e

def go_tail(c: Bool, -a: String, -b: String, e: {String.eq.go(a, b, c) == True{} : Bool}) -> {String.eq(a, b) == True{} : Bool}:
  match c:
    case True{}:
      e
    case False{}:
      no_false({String.eq(a, b) == True{} : Bool}, e)

def cons_eq(+h: Char, +k: Char, +t: String, +r: String, hc: {h == k : Char}, hs: {t == r : String}) -> {SCon{h, t} == SCon{k, r} : String}:
  %hc : {SCon{h, t} == SCon{_, r} : String}
  %hs : {SCon{h, t} == SCon{h, _} : String}
  {==}

# String.eq(a, b) is True only for a and b the same string
def string_eq(a: String, b: String, +e: {String.eq(a, b) == True{} : Bool}) -> {a == b : String}:
  match a b:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{_, _}:
      no_false({SNil{} == b : String}, e)
    case SCon{_, _} SNil{}:
      no_false({a == SNil{} : String}, e)
    case SCon{+h, +t} SCon{+k, +r}:
      cons_eq(h, k, t, r, char_eq(h, k, go_head(Char.is_eq(h, k), t, r, e)), string_eq(t, r, go_tail(Char.is_eq(h, k), t, r, e)))
