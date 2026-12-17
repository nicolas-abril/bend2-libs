# FormalStrings.bend's relations, proved twice over.
#
# Against the paper: each relation holds exactly when the strings its rule
# asks for exist. A character is compared by Char.is_eq, a U32 primitive
# about which the checker knows no algebra, so "the same string" is said in
# two ways: t == q . s is equality itself, and q is p when String.eq(q, p)
# is True (Char.is_eq on every character). STARTS WITH's rule then reads:
# t starts with p exactly when t == q . s for some s and some q that is p.
#   only if: the laws prefix_exists, suffix_exists, infix_exists
#   if:      prefix_of_parts, suffix_of_parts, infix_of_parts
#
# Against the evaluator: Base's String.starts_with, String.ends_with and
# String.contains compute the three relations (starts_ok, ends_ok,
# contains_ok), so E.apply_binary answers what the semantics defines
# (starts_with_value, ends_with_value, contains_value).
#
# The last section (the value lemmas) is written by
# tools/formal_strings_gen.py.
import Base
import ./Ast.bend as A
import ./Runtime.bend as R
import ./ExprEval.bend as E
import ./Outcome.bend as O
import ./FormalStrings.bend as S

# --- Booleans and numbers ------------------------------------------------------

def IsFalse(b: Bool) -> Type:
  match b:
    case False{}:
      Unit
    case True{}:
      Empty

def IsZero(n: Nat) -> Type:
  match n:
    case 0n:
      Unit
    case 1n+p:
      Empty

def IsSucc(n: Nat) -> Type:
  match n:
    case 0n:
      Empty
    case 1n+p:
      Unit

# False is not True
def no_ft(e: {False{} == True{} : Bool}) -> Empty:
  %e : IsFalse(_)
  Unit{}

# a successor is not zero, either way round
def no_s0(-n: Nat, e: {1n+n == 0n : Nat}) -> Empty:
  %e : IsSucc(_)
  Unit{}

def no_0s(-n: Nat, e: {0n == 1n+n : Nat}) -> Empty:
  %e : IsZero(_)
  Unit{}

def or_true(c: Bool) -> {Bool.or(c, True{}) == True{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

def or_false(c: Bool) -> {Bool.or(c, False{}) == c : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      {==}

def pred(n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+p:
      p

def sub_zero(a: Nat) -> {Nat.sub(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+p:
      {==}

# a - b == 0 gives a - (b + 1) == 0
def sub_stays_zero(a: Nat, b: Nat, e: {Nat.sub(a, b) == 0n : Nat}) -> {Nat.sub(a, 1n+b) == 0n : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+ap:
      match b:
        case 0n:
          Empty.absurd({Nat.sub(1n+ap, 1n) == 0n : Nat}, no_s0(ap, e))
        case 1n+bp:
          sub_stays_zero(ap, bp, e)

# a - b == k + 1 gives a - (b + 1) == k
def sub_one_more(a: Nat, b: Nat, -k: Nat, e: {Nat.sub(a, b) == 1n+k : Nat}) -> {Nat.sub(a, 1n+b) == k : Nat}:
  match a:
    case 0n:
      Empty.absurd({Nat.sub(0n, 1n+b) == k : Nat}, no_0s(k, e))
    case 1n+ap:
      match b:
        case 0n:
          %Equal.sym(Nat, Nat.sub(ap, 0n), ap, sub_zero(ap)) : {_ == k : Nat}
          Equal.cong(Nat, Nat, pred, 1n+ap, 1n+k, e)
        case 1n+bp:
          sub_one_more(ap, bp, k, e)

# --- String.eq -------------------------------------------------------------------

# String.eq.go is "the heads are the same and the tails are equal"
def go_head(c: Bool, -a: String, -b: String, e: {String.eq.go(a, b, c) == True{} : Bool}) -> {c == True{} : Bool}:
  match c:
    case False{}:
      e
    case True{}:
      {==}

def go_tail(c: Bool, -a: String, -b: String, e: {String.eq.go(a, b, c) == True{} : Bool}) -> {String.eq(a, b) == True{} : Bool}:
  match c:
    case False{}:
      Empty.absurd({String.eq(a, b) == True{} : Bool}, no_ft(e))
    case True{}:
      e

def go_false(c: Bool, -a: String, -b: String, e: {String.eq(a, b) == False{} : Bool}) -> {String.eq.go(a, b, c) == False{} : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      e

def go_and(c: Bool, -a: String, -b: String, -r: Bool, ih: {String.eq(a, b) == r : Bool}) -> {String.eq.go(a, b, c) == Bool.and(c, r) : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      ih

# --- STARTS WITH against the paper ---------------------------------------------

# the strings of the rule, for a t that starts with p: the part of t that
# lies over p, and what follows it
def prefix_part(p: String, t: String) -> String:
  match p t:
    case SNil{} _:
      SNil{}
    case SCon{y, yt} SNil{}:
      SNil{}
    case SCon{y, yt} SCon{x, xt}:
      SCon{x, prefix_part(yt, xt)}

def prefix_rest(p: String, t: String) -> String:
  match p t:
    case SNil{} t:
      t
    case SCon{y, yt} SNil{}:
      SNil{}
    case SCon{y, yt} SCon{x, xt}:
      prefix_rest(yt, xt)

# the two always make t
def prefix_join(p: String, t: String) -> {t == String.append(prefix_part(p, t), prefix_rest(p, t)) : String}:
  match p t:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{x, xt}:
      {==}
    case SCon{y, yt} SNil{}:
      {==}
    case SCon{y, yt} SCon{x, xt}:
      %prefix_join(yt, xt) : {SCon{x, xt} == SCon{x, _} : String}
      {==}

# and the part over p is p exactly when t starts with p
def prefix_same(p: String, t: String) -> {String.eq(prefix_part(p, t), p) == S.is_prefix(p, t) : Bool}:
  match p t:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{x, xt}:
      {==}
    case SCon{y, yt} SNil{}:
      {==}
    case SCon{+y, +yt} SCon{+x, +xt}:
      go_and(Char.is_eq(x, y), prefix_part(yt, xt), yt, S.is_prefix(yt, xt), prefix_same(yt, xt))

# only if: a t that starts with p is q . s for some s and a q that is p
law prefix_exists:
  for +p: String
  for +t: String
  for e: {S.is_prefix(p, t) == True{} : Bool}
  exs q: String
  exs s: String
  {t == String.append(q, s) : String} & {String.eq(q, p) == True{} : Bool}

def prefix_exists(p, t, e):
  (prefix_part(p, t), (prefix_rest(p, t), (prefix_join(p, t), Equal.trans(Bool, String.eq(prefix_part(p, t), p), S.is_prefix(p, t), True{}, prefix_same(p, t), e))))

# if: q . s starts with p, for any s and a q that is p
def prefix_of_parts(p: String, q: String, -s: String, +e: {String.eq(q, p) == True{} : Bool}) -> {S.is_prefix(p, String.append(q, s)) == True{} : Bool}:
  match p:
    case SNil{}:
      {==}
    case SCon{+y, +yt}:
      match q:
        case SNil{}:
          Empty.absurd({S.is_prefix(SCon{y, yt}, String.append(SNil{}, s)) == True{} : Bool}, no_ft(e))
        case SCon{+x, +xq}:
          %Equal.sym(Bool, Char.is_eq(x, y), True{}, go_head(Char.is_eq(x, y), xq, yt, e)) : {Bool.and(_, S.is_prefix(yt, String.append(xq, s))) == True{} : Bool}
          prefix_of_parts(yt, xq, s, go_tail(Char.is_eq(x, y), xq, yt, e))

# --- ENDS WITH against the paper ------------------------------------------------

# the strings of the rule, for a t that ends with p: what comes before the
# first tail of t that is p, and that tail
def suffix_before(+p: String, t: String) -> String:
  match t:
    case SNil{}:
      SNil{}
    case SCon{+h, +tt}:
      Bool.pick(String, String.eq(SCon{h, tt}, p), SNil{}, SCon{h, suffix_before(p, tt)})

def suffix_part(+p: String, t: String) -> String:
  match t:
    case SNil{}:
      SNil{}
    case SCon{+h, +tt}:
      Bool.pick(String, String.eq(SCon{h, tt}, p), SCon{h, tt}, suffix_part(p, tt))

def suffix_join_step(c: Bool, -h: Char, -tt: String, -s: String, -q: String, ih: {tt == String.append(s, q) : String}) -> {SCon{h, tt} == String.append(Bool.pick(String, c, SNil{}, SCon{h, s}), Bool.pick(String, c, SCon{h, tt}, q)) : String}:
  match c:
    case False{}:
      %ih : {SCon{h, tt} == SCon{h, _} : String}
      {==}
    case True{}:
      {==}

# the two always make t
def suffix_join(+p: String, t: String) -> {t == String.append(suffix_before(p, t), suffix_part(p, t)) : String}:
  match t:
    case SNil{}:
      {==}
    case SCon{+h, +tt}:
      suffix_join_step(String.eq(SCon{h, tt}, p), h, tt, suffix_before(p, tt), suffix_part(p, tt), suffix_join(p, tt))

def suffix_same_step(c: Bool, -t: String, -p: String, -q: String, -r: Bool, ec: {String.eq(t, p) == c : Bool}, ih: {String.eq(q, p) == r : Bool}) -> {String.eq(Bool.pick(String, c, t, q), p) == Bool.or(c, r) : Bool}:
  match c:
    case False{}:
      ih
    case True{}:
      ec

# and the tail is p exactly when t ends with p
def suffix_same(+p: String, t: String) -> {String.eq(suffix_part(p, t), p) == S.is_suffix(p, t) : Bool}:
  match t:
    case SNil{}:
      {==}
    case SCon{+h, +tt}:
      suffix_same_step(String.eq(SCon{h, tt}, p), SCon{h, tt}, p, suffix_part(p, tt), S.is_suffix(p, tt), {==}, suffix_same(p, tt))

# only if: a t that ends with p is s . q for some s and a q that is p
law suffix_exists:
  for +p: String
  for +t: String
  for e: {S.is_suffix(p, t) == True{} : Bool}
  exs s: String
  exs q: String
  {t == String.append(s, q) : String} & {String.eq(q, p) == True{} : Bool}

def suffix_exists(p, t, e):
  (suffix_before(p, t), (suffix_part(p, t), (suffix_join(p, t), Equal.trans(Bool, String.eq(suffix_part(p, t), p), S.is_suffix(p, t), True{}, suffix_same(p, t), e))))

# a string that is p ends with p
def suffix_of_self(q: String, -p: String, e: {String.eq(q, p) == True{} : Bool}) -> {S.is_suffix(p, q) == True{} : Bool}:
  match q:
    case SNil{}:
      e
    case SCon{h, qt}:
      %Equal.sym(Bool, String.eq(SCon{h, qt}, p), True{}, e) : {Bool.or(_, S.is_suffix(p, qt)) == True{} : Bool}
      {==}

# if: s . q ends with p, for any s and a q that is p
def suffix_of_parts(s: String, +q: String, +p: String, e: {String.eq(q, p) == True{} : Bool}) -> {S.is_suffix(p, String.append(s, q)) == True{} : Bool}:
  match s:
    case SNil{}:
      suffix_of_self(q, p, e)
    case SCon{+c, +st}:
      %Equal.sym(Bool, S.is_suffix(p, String.append(st, q)), True{}, suffix_of_parts(st, q, p, e)) : {Bool.or(String.eq(SCon{c, String.append(st, q)}, p), _) == True{} : Bool}
      or_true(String.eq(SCon{c, String.append(st, q)}, p))

# --- CONTAINS against the paper -------------------------------------------------

# the strings of the rule, for a t that contains p: what comes before the
# first tail of t that starts with p, the part of that tail that lies over
# p, and what follows it
def infix_before(+p: String, t: String) -> String:
  match t:
    case SNil{}:
      SNil{}
    case SCon{+h, +tt}:
      Bool.pick(String, S.is_prefix(p, SCon{h, tt}), SNil{}, SCon{h, infix_before(p, tt)})

def infix_part(+p: String, t: String) -> String:
  match t:
    case SNil{}:
      prefix_part(p, SNil{})
    case SCon{+h, +tt}:
      Bool.pick(String, S.is_prefix(p, SCon{h, tt}), prefix_part(p, SCon{h, tt}), infix_part(p, tt))

def infix_after(+p: String, t: String) -> String:
  match t:
    case SNil{}:
      prefix_rest(p, SNil{})
    case SCon{+h, +tt}:
      Bool.pick(String, S.is_prefix(p, SCon{h, tt}), prefix_rest(p, SCon{h, tt}), infix_after(p, tt))

def infix_join_step(c: Bool, -h: Char, -tt: String, -q0: String, -r0: String, -s: String, -q: String, -r: String, here: {SCon{h, tt} == String.append(q0, r0) : String}, ih: {tt == String.append(s, String.append(q, r)) : String}) -> {SCon{h, tt} == String.append(Bool.pick(String, c, SNil{}, SCon{h, s}), String.append(Bool.pick(String, c, q0, q), Bool.pick(String, c, r0, r))) : String}:
  match c:
    case False{}:
      %ih : {SCon{h, tt} == SCon{h, _} : String}
      {==}
    case True{}:
      here

# the three always make t
def infix_join(+p: String, t: String) -> {t == String.append(infix_before(p, t), String.append(infix_part(p, t), infix_after(p, t))) : String}:
  match t:
    case SNil{}:
      prefix_join(p, SNil{})
    case SCon{+h, +tt}:
      infix_join_step(S.is_prefix(p, SCon{h, tt}), h, tt, prefix_part(p, SCon{h, tt}), prefix_rest(p, SCon{h, tt}), infix_before(p, tt), infix_part(p, tt), infix_after(p, tt), prefix_join(p, SCon{h, tt}), infix_join(p, tt))

def infix_same_step(c: Bool, -q0: String, -p: String, -q: String, -r: Bool, ec: {String.eq(q0, p) == c : Bool}, ih: {String.eq(q, p) == r : Bool}) -> {String.eq(Bool.pick(String, c, q0, q), p) == Bool.or(c, r) : Bool}:
  match c:
    case False{}:
      ih
    case True{}:
      ec

# and the middle one is p exactly when t contains p
def infix_same(+p: String, t: String) -> {String.eq(infix_part(p, t), p) == S.is_infix(p, t) : Bool}:
  match t:
    case SNil{}:
      prefix_same(p, SNil{})
    case SCon{+h, +tt}:
      infix_same_step(S.is_prefix(p, SCon{h, tt}), prefix_part(p, SCon{h, tt}), p, infix_part(p, tt), S.is_infix(p, tt), prefix_same(p, SCon{h, tt}), infix_same(p, tt))

# only if: a t that contains p is s1 . q . s2 for some s1, s2 and a q that
# is p
law infix_exists:
  for +p: String
  for +t: String
  for e: {S.is_infix(p, t) == True{} : Bool}
  exs s1: String
  exs q: String
  exs s2: String
  {t == String.append(s1, String.append(q, s2)) : String} & {String.eq(q, p) == True{} : Bool}

def infix_exists(p, t, e):
  (infix_before(p, t), (infix_part(p, t), (infix_after(p, t), (infix_join(p, t), Equal.trans(Bool, String.eq(infix_part(p, t), p), S.is_infix(p, t), True{}, infix_same(p, t), e)))))

# a string that starts with p contains p
def infix_of_prefix(t: String, -p: String, e: {S.is_prefix(p, t) == True{} : Bool}) -> {S.is_infix(p, t) == True{} : Bool}:
  match t:
    case SNil{}:
      e
    case SCon{h, tt}:
      %Equal.sym(Bool, S.is_prefix(p, SCon{h, tt}), True{}, e) : {Bool.or(_, S.is_infix(p, tt)) == True{} : Bool}
      {==}

# if: s1 . q . s2 contains p, for any s1, s2 and a q that is p
def infix_of_parts(s1: String, +q: String, +p: String, +s2: String, e: {String.eq(q, p) == True{} : Bool}) -> {S.is_infix(p, String.append(s1, String.append(q, s2))) == True{} : Bool}:
  match s1:
    case SNil{}:
      infix_of_prefix(String.append(q, s2), p, prefix_of_parts(p, q, s2, e))
    case SCon{+c, +st}:
      %Equal.sym(Bool, S.is_infix(p, String.append(st, String.append(q, s2))), True{}, infix_of_parts(st, q, p, s2, e)) : {Bool.or(S.is_prefix(p, SCon{c, String.append(st, String.append(q, s2))}), _) == True{} : Bool}
      or_true(S.is_prefix(p, SCon{c, String.append(st, String.append(q, s2))}))

# --- the evaluator's STARTS WITH -------------------------------------------------

def starts_step(c: Bool, -yt: String, -xt: String, -r: Bool, ih: {String.starts_with.go(yt, xt) == r : Bool}) -> {String.starts_with.go.if(yt, xt, c) == Bool.and(c, r) : Bool}:
  match c:
    case False{}:
      {==}
    case True{}:
      ih

# Base's String.starts_with is the same walk
def starts_ok(p: String, t: String) -> {String.starts_with(t, p) == S.is_prefix(p, t) : Bool}:
  match p t:
    case SNil{} SNil{}:
      {==}
    case SNil{} SCon{x, xt}:
      {==}
    case SCon{y, yt} SNil{}:
      {==}
    case SCon{+y, +yt} SCon{+x, +xt}:
      starts_step(Char.is_eq(x, y), yt, xt, S.is_prefix(yt, xt), starts_ok(yt, xt))

# --- the evaluator's CONTAINS ----------------------------------------------------

# String.contains.pre is "the heads were the same, and p is a prefix of s"
def contains_pre(p: String, s: String, c: Bool) -> {String.contains.pre(p, s, c) == Bool.and(c, S.is_prefix(p, s)) : Bool}:
  match p:
    case SNil{}:
      match s:
        case SNil{}:
          match c:
            case False{}:
              {==}
            case True{}:
              {==}
        case SCon{x, xt}:
          match c:
            case False{}:
              {==}
            case True{}:
              {==}
    case SCon{+y, +yt}:
      match s:
        case SNil{}:
          match c:
            case False{}:
              {==}
            case True{}:
              {==}
        case SCon{+x, +xt}:
          match c:
            case False{}:
              {==}
            case True{}:
              contains_pre(yt, xt, Char.is_eq(x, y))

# String.contains.at is "p is a prefix of h . t"
def contains_at(p: String, +h: Char, +t: String) -> {String.contains.at(p, h, t) == S.is_prefix(p, SCon{h, t}) : Bool}:
  match p:
    case SNil{}:
      {==}
    case SCon{+y, +yt}:
      contains_pre(yt, t, Char.is_eq(h, y))

def contains_step(c: Bool, -tt: String, -p: String, -r: Bool, ih: {String.contains(tt, p) == r : Bool}) -> {String.contains.if(tt, p, c) == Bool.or(c, r) : Bool}:
  match c:
    case False{}:
      ih
    case True{}:
      {==}

# Base's String.contains tries p as a prefix of every tail of t
def contains_ok(t: String, +p: String) -> {String.contains(t, p) == S.is_infix(p, t) : Bool}:
  match t:
    case SNil{}:
      match p:
        case SNil{}:
          {==}
        case SCon{y, yt}:
          {==}
    case SCon{+h, +tt}:
      %contains_at(p, h, tt) : {String.contains.if(tt, p, String.contains.at(p, h, tt)) == Bool.or(_, S.is_infix(p, tt)) : Bool}
      contains_step(String.contains.at(p, h, tt), tt, p, S.is_infix(p, tt), contains_ok(tt, p))

# --- the evaluator's ENDS WITH ---------------------------------------------------
# Base drops from t all but its last length(p) characters and compares what
# is left with p. is_suffix tries every tail; the lengths say which tail
# can be p: none when t is shorter, and only that one otherwise.

def add_succ(a: Nat, -b: Nat) -> {Nat.add(a, 1n+b) == 1n+Nat.add(a, b) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+k:
      %add_succ(k, b) : {1n+Nat.add(k, 1n+b) == 1n+_ : Nat}
      {==}

def add_zero(a: Nat) -> {Nat.add(a, 0n) == a : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+k:
      %add_zero(k) : {1n+Nat.add(k, 0n) == 1n+_ : Nat}
      {==}

# Base's counting loop counts the length
def len_add(s: String, +n: Nat) -> {String.ends_with.len(s, n) == Nat.add(String.length(s), n) : Nat}:
  match s:
    case SNil{}:
      {==}
    case SCon{h, +t}:
      %add_succ(String.length(t), n) : {String.ends_with.len(t, 1n+n) == _ : Nat}
      len_add(t, 1n+n)

def len_ok(+s: String) -> {String.ends_with.len(s, 0n) == String.length(s) : Nat}:
  %add_zero(String.length(s)) : {String.ends_with.len(s, 0n) == _ : Nat}
  len_add(s, 0n)

# a string no longer than pt is not c . pt
def eq_shorter(t: String, pt: String, +c: Char, e: {Nat.sub(String.length(t), String.length(pt)) == 0n : Nat}) -> {String.eq(t, SCon{c, pt}) == False{} : Bool}:
  match t:
    case SNil{}:
      {==}
    case SCon{+h, +t2}:
      match pt:
        case SNil{}:
          Empty.absurd({String.eq(SCon{h, t2}, SCon{c, SNil{}}) == False{} : Bool}, no_s0(String.length(t2), e))
        case SCon{+c2, +pt2}:
          go_false(Char.is_eq(h, c), t2, SCon{c2, pt2}, eq_shorter(t2, pt2, c2, e))

# a string longer than p is not p
def eq_longer(t: String, p: String, -k: Nat, e: {Nat.sub(String.length(t), String.length(p)) == 1n+k : Nat}) -> {String.eq(t, p) == False{} : Bool}:
  match t:
    case SNil{}:
      Empty.absurd({String.eq(SNil{}, p) == False{} : Bool}, no_0s(k, e))
    case SCon{+h, +t2}:
      match p:
        case SNil{}:
          {==}
        case SCon{+c, +pt}:
          go_false(Char.is_eq(h, c), t2, pt, eq_longer(t2, pt, k, e))

# a string no longer than pt does not end with c . pt
def suffix_shorter(t: String, +pt: String, +c: Char, +e: {Nat.sub(String.length(t), String.length(pt)) == 0n : Nat}) -> {S.is_suffix(SCon{c, pt}, t) == False{} : Bool}:
  match t:
    case SNil{}:
      {==}
    case SCon{+h, +t2}:
      match pt:
        case SNil{}:
          Empty.absurd({S.is_suffix(SCon{c, SNil{}}, SCon{h, t2}) == False{} : Bool}, no_s0(String.length(t2), e))
        case SCon{+c2, +pt2}:
          %Equal.sym(Bool, S.is_suffix(SCon{c, SCon{c2, pt2}}, t2), False{}, suffix_shorter(t2, SCon{c2, pt2}, c, sub_stays_zero(String.length(t2), String.length(pt2), e))) : {Bool.or(String.eq.go(t2, SCon{c2, pt2}, Char.is_eq(h, c)), _) == False{} : Bool}
          %Equal.sym(Bool, String.eq.go(t2, SCon{c2, pt2}, Char.is_eq(h, c)), False{}, go_false(Char.is_eq(h, c), t2, SCon{c2, pt2}, eq_shorter(t2, pt2, c2, e))) : {Bool.or(_, False{}) == False{} : Bool}
          {==}

# one more character h in front of tt, by d = length(tt) - length(pt):
# at 0 only h . tt can be c . pt; above 0 it is too long, and the tail that
# Base compares is the one it compares for tt
def ends_step(d: Nat, +h: Char, +tt: String, +c: Char, +pt: String, +e: {Nat.sub(String.length(tt), String.length(pt)) == d : Nat}, ih: {String.eq(String.drop(tt, Nat.sub(String.length(tt), 1n+String.length(pt))), SCon{c, pt}) == S.is_suffix(SCon{c, pt}, tt) : Bool}) -> {String.eq(String.drop(SCon{h, tt}, d), SCon{c, pt}) == Bool.or(String.eq.go(tt, pt, Char.is_eq(h, c)), S.is_suffix(SCon{c, pt}, tt)) : Bool}:
  match d:
    case 0n:
      %Equal.sym(Bool, S.is_suffix(SCon{c, pt}, tt), False{}, suffix_shorter(tt, pt, c, e)) : {String.eq.go(tt, pt, Char.is_eq(h, c)) == Bool.or(String.eq.go(tt, pt, Char.is_eq(h, c)), _) : Bool}
      Equal.sym(Bool, Bool.or(String.eq.go(tt, pt, Char.is_eq(h, c)), False{}), String.eq.go(tt, pt, Char.is_eq(h, c)), or_false(String.eq.go(tt, pt, Char.is_eq(h, c))))
    case 1n+k:
      %Equal.sym(Bool, String.eq.go(tt, pt, Char.is_eq(h, c)), False{}, go_false(Char.is_eq(h, c), tt, pt, eq_longer(tt, pt, k, e))) : {String.eq(String.drop(tt, k), SCon{c, pt}) == Bool.or(_, S.is_suffix(SCon{c, pt}, tt)) : Bool}
      %sub_one_more(String.length(tt), String.length(pt), k, e) : {String.eq(String.drop(tt, _), SCon{c, pt}) == S.is_suffix(SCon{c, pt}, tt) : Bool}
      ih

# dropping all but the last length(c . pt) characters leaves c . pt exactly
# when t ends with it
def ends_drop(t: String, +c: Char, +pt: String) -> {String.eq(String.drop(t, Nat.sub(String.length(t), 1n+String.length(pt))), SCon{c, pt}) == S.is_suffix(SCon{c, pt}, t) : Bool}:
  match t:
    case SNil{}:
      {==}
    case SCon{+h, +tt}:
      ends_step(Nat.sub(String.length(tt), String.length(pt)), h, tt, c, pt, {==}, ends_drop(tt, c, pt))

# every string ends with the empty string
def suffix_empty(t: String) -> {True{} == S.is_suffix(SNil{}, t) : Bool}:
  match t:
    case SNil{}:
      {==}
    case SCon{h, tt}:
      suffix_empty(tt)

# Base's String.ends_with
def ends_ok(+t: String, p: String) -> {String.ends_with(t, p) == S.is_suffix(p, t) : Bool}:
  match p:
    case SNil{}:
      suffix_empty(t)
    case SCon{+c, +pt}:
      %Equal.sym(Nat, String.ends_with.len(t, 0n), String.length(t), len_ok(t)) : {String.eq(String.drop(t, Nat.sub(_, String.ends_with.len(SCon{c, pt}, 0n))), SCon{c, pt}) == S.is_suffix(SCon{c, pt}, t) : Bool}
      %Equal.sym(Nat, String.ends_with.len(SCon{c, pt}, 0n), String.length(SCon{c, pt}), len_ok(SCon{c, pt})) : {String.eq(String.drop(t, Nat.sub(String.length(t), _)), SCon{c, pt}) == S.is_suffix(SCon{c, pt}, t) : Bool}
      ends_drop(t, c, pt)

# --- values ----------------------------------------------------------------------

def starts_with_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(S.v_starts_with(a, b), E.apply_binary(A.binary_starts_with{}, a, b)):
  # gen: starts_with_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          Equal.cong(Bool, R.CypherEval<A.CypherValue>, r => R.eval_ok{A.cypher_bool{r}}, String.starts_with(x0, y0), S.is_prefix(y0, x0), starts_ok(y0, x0))
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end

def ends_with_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(S.v_ends_with(a, b), E.apply_binary(A.binary_ends_with{}, a, b)):
  # gen: ends_with_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          Equal.cong(Bool, R.CypherEval<A.CypherValue>, r => R.eval_ok{A.cypher_bool{r}}, String.ends_with(x0, y0), S.is_suffix(y0, x0), ends_ok(x0, y0))
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end

def contains_right(+a: A.CypherValue, +b: A.CypherValue) -> O.Right(S.v_contains(a, b), E.apply_binary(A.binary_contains{}, a, b)):
  # gen: contains_cases
  match a:
    case A.cypher_null{}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bool{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_integer{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_float{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_string{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          Equal.cong(Bool, R.CypherEval<A.CypherValue>, r => R.eval_ok{A.cypher_bool{r}}, String.contains(x0, y0), S.is_infix(y0, x0), contains_ok(x0, y0))
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_bytes{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_date{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_time{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_time{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_local_datetime{+x0, +x1}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_datetime{+x0, +x1, +x2, +x3}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_duration{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_point{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_list{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_map{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_node{A.cypher_node_value{+x0, +x1, +x2}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_relationship{A.cypher_relationship_value{+x0, +x1, +x2, +x3, +x4}}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
    case A.cypher_path{+x0}:
      match b:
        case A.cypher_null{}:
          {==}
        case A.cypher_bool{+y0}:
          {==}
        case A.cypher_integer{+y0}:
          {==}
        case A.cypher_float{+y0}:
          {==}
        case A.cypher_string{+y0}:
          {==}
        case A.cypher_bytes{+y0}:
          {==}
        case A.cypher_date{+y0}:
          {==}
        case A.cypher_time{+y0, +y1}:
          {==}
        case A.cypher_local_time{+y0}:
          {==}
        case A.cypher_local_datetime{+y0, +y1}:
          {==}
        case A.cypher_datetime{+y0, +y1, +y2, +y3}:
          {==}
        case A.cypher_duration{+y0}:
          {==}
        case A.cypher_point{+y0}:
          {==}
        case A.cypher_list{+y0}:
          {==}
        case A.cypher_map{+y0}:
          {==}
        case A.cypher_node{A.cypher_node_value{+y0, +y1, +y2}}:
          {==}
        case A.cypher_relationship{A.cypher_relationship_value{+y0, +y1, +y2, +y3, +y4}}:
          {==}
        case A.cypher_path{+y0}:
          {==}
  # end
