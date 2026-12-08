# A word as its list of bits, least significant first: or/and are
# pointwise, shl conses a zero (dropping the top bit), shr drops the
# bottom bit (padding a zero on top), and S.bitsn(k, v) is the first k
# bits padded with zeros. Used by the Tables layer (proof/tables.bend).
import Base
import ../../proof-kit/bits.bend as Bits
import ../../proof-kit/array.bend as Arr
import ./spec.bend as S

def wl(+n: Nat, +w: Word(n)) -> List<&2, Bool>:
  match n:
    case 0n:
      []
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          Con{b, wl(p, t)}

def wu(+v: U32) -> List<&2, Bool>:
  match v:
    case U32{+w}:
      wl(32n, w)

# the first k bits, zeros past the end
def tz(+k: Nat, +l: List<&2, Bool>) -> List<&2, Bool>:
  match k:
    case 0n:
      []
    case 1n+(+j):
      match l:
        case Nil{}:
          Con{False{}, tz(j, [])}
        case Con{+h, +t}:
          Con{h, tz(j, t)}

# the first k bits (no padding)
def tk(+k: Nat, +l: List<&2, Bool>) -> List<&2, Bool>:
  match k:
    case 0n:
      []
    case 1n+(+j):
      match l:
        case Nil{}:
          []
        case Con{+h, +t}:
          Con{h, tk(j, t)}

# pointwise or; the longer list's tail stays
def lor(+a: List<&2, Bool>, +b: List<&2, Bool>) -> List<&2, Bool>:
  match a:
    case Nil{}:
      b
    case Con{+x, +s}:
      match b:
        case Nil{}:
          Con{x, s}
        case Con{+y, +u}:
          Con{Bool.or(x, y), lor(s, u)}

def pred(+n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+(+p):
      p

# Small facts
# -----------

def nclash(-A: Type, +p: Nat, +h: {0n == 1n+p : Nat}) -> A:
  Arr.C1.Bool.clash.tf(A, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+p, h))

def succ.inj(+a: Nat, +b: Nat, +h: {1n+a == 1n+b : Nat}) -> {a == b : Nat}:
  Equal.cong(Nat, Nat, z => pred(z), 1n+a, 1n+b, h)

def lt0(+x: Nat) -> {Nat.is_lt(x, 0n) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      {==}

def or.f(+x: Bool) -> {Bool.or(x, False{}) == x : Bool}:
  match x:
    case False{}:
      {==}
    case True{}:
      {==}

# Lists
# -----

def tz.nil(+k: Nat) -> {tz(k, []) == S.zeros(k) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, tz(j, []), S.zeros(j), tz.nil(j))

def tz.len(+k: Nat, +l: List<&2, Bool>) -> {S.blen(tz(k, l)) == k : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      match l:
        case Nil{}:
          Equal.cong(Nat, Nat, z => 1n+z, S.blen(tz(j, [])), j, tz.len(j, []))
        case Con{+h, +t}:
          Equal.cong(Nat, Nat, z => 1n+z, S.blen(tz(j, t)), j, tz.len(j, t))

# a zero appended past the end changes no read
def tz.snoc(+k: Nat, +l: List<&2, Bool>) -> {tz(k, S.app(l, [False{}])) == tz(k, l) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      match l:
        case Nil{}:
          {==}
        case Con{+h, +t}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{h, r}, tz(j, S.app(t, [False{}])), tz(j, t), tz.snoc(j, t))

# reading k bits of the first m, k <= m
def tz.tk(+k: Nat, +m: Nat, +l: List<&2, Bool>, +h: {Nat.is_le(k, m) == True{} : Bool}) -> {tz(k, tk(m, l)) == tz(k, l) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      match m:
        case 0n:
          Arr.C1.Bool.clash.ft({tz(1n+j, tk(0n, l)) == tz(1n+j, l) : List<&2, Bool>}, h)
        case 1n+(+i):
          match l:
            case Nil{}:
              {==}
            case Con{+x, +t}:
              Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{x, r}, tz(j, tk(i, t)), tz(j, t), tz.tk(j, i, t, h))

def lor.nil(+a: List<&2, Bool>) -> {lor(a, []) == a : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{+x, +s}:
      {==}

def tz.lor(+k: Nat, +a: List<&2, Bool>, +b: List<&2, Bool>) -> {tz(k, lor(a, b)) == lor(tz(k, a), tz(k, b)) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      match a:
        case Nil{}:
          match b:
            case Nil{}:
              Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{False{}, r}, tz(j, []), lor(tz(j, []), tz(j, [])), tz.lor(j, [], []))
            case Con{+y, +u}:
              Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{y, r}, tz(j, u), lor(tz(j, []), tz(j, u)), tz.lor(j, [], u))
        case Con{+x, +s}:
          match b:
            case Nil{}:
              Equal.trans(List<&2, Bool>, Con{x, tz(j, s)}, Con{x, lor(tz(j, s), tz(j, []))}, Con{Bool.or(x, False{}), lor(tz(j, s), tz(j, []))},
                Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{x, r}, tz(j, s), lor(tz(j, s), tz(j, [])), Equal.trans(List<&2, Bool>, tz(j, s), tz(j, lor(s, [])), lor(tz(j, s), tz(j, [])), Equal.cong(List<&2, Bool>, List<&2, Bool>, r => tz(j, r), s, lor(s, []), Equal.sym(List<&2, Bool>, lor(s, []), s, lor.nil(s))), tz.lor(j, s, []))),
                Equal.cong(Bool, List<&2, Bool>, z => Con{z, lor(tz(j, s), tz(j, []))}, x, Bool.or(x, False{}), Equal.sym(Bool, Bool.or(x, False{}), x, or.f(x))))
            case Con{+y, +u}:
              Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{Bool.or(x, y), r}, tz(j, lor(s, u)), lor(tz(j, s), tz(j, u)), tz.lor(j, s, u))

def zeros.add(+a: Nat, +b: Nat) -> {S.zeros(Nat.add(a, b)) == S.app(S.zeros(a), S.zeros(b)) : List<&2, Bool>}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{False{}, r}, S.zeros(Nat.add(p, b)), S.app(S.zeros(p), S.zeros(b)), zeros.add(p, b))

# zeros or'ed under a list of the same length leave it
def lor.zl(+e: Nat, +B: List<&2, Bool>, +hB: {S.blen(B) == e : Nat}) -> {lor(S.zeros(e), B) == B : List<&2, Bool>}:
  match e:
    case 0n:
      match B:
        case Nil{}:
          {==}
        case Con{+y, +u}:
          {==}
    case 1n+(+p):
      match B:
        case Nil{}:
          nclash({lor(S.zeros(1n+p), []) == [] : List<&2, Bool>}, p, hB)
        case Con{+y, +u}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{y, r}, lor(S.zeros(p), u), u, lor.zl(p, u, succ.inj(S.blen(u), p, hB)))

# A then zeros, or'ed with zeros then B: A then B
def lor.app(+A: List<&2, Bool>, +B: List<&2, Bool>, +l: Nat, +e: Nat, +hA: {S.blen(A) == l : Nat}, +hB: {S.blen(B) == e : Nat}) -> {lor(S.app(A, S.zeros(e)), S.app(S.zeros(l), B)) == S.app(A, B) : List<&2, Bool>}:
  match A:
    case Nil{}:
      match l:
        case 0n:
          lor.zl(e, B, hB)
        case 1n+(+p):
          nclash({lor(S.app([], S.zeros(e)), S.app(S.zeros(1n+p), B)) == S.app([], B) : List<&2, Bool>}, p, hA)
    case Con{+x, +s}:
      match l:
        case 0n:
          nclash({lor(S.app(Con{x, s}, S.zeros(e)), S.app(S.zeros(0n), B)) == S.app(Con{x, s}, B) : List<&2, Bool>}, S.blen(s), Equal.sym(Nat, 1n+S.blen(s), 0n, hA))
        case 1n+(+p):
          +L = lor(S.app(s, S.zeros(e)), S.app(S.zeros(p), B))
          Equal.trans(List<&2, Bool>, Con{Bool.or(x, False{}), L}, Con{x, L}, Con{x, S.app(s, B)},
            Equal.cong(Bool, List<&2, Bool>, z => Con{z, L}, Bool.or(x, False{}), x, or.f(x)),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{x, r}, L, S.app(s, B), lor.app(s, B, p, e, succ.inj(S.blen(s), p, hA), hB)))

# Words
# -----

def wl.or(+n: Nat, +a: Word(n), +b: Word(n)) -> {wl(n, Word.or(n, a, b)) == lor(wl(n, a), wl(n, b)) : List<&2, Bool>}:
  match n:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b:
        case WCon{+x, +s} WCon{+y, +u}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{Bool.or(x, y), r}, wl(p, Word.or(p, s, u)), lor(wl(p, s), wl(p, u)), wl.or(p, s, u))

def wu.or(+a: U32, +b: U32) -> {wu(U32.or(a, b)) == lor(wu(a), wu(b)) : List<&2, Bool>}:
  match a b:
    case U32{+x} U32{+y}:
      wl.or(32n, x, y)

# shr: the bits past the first, a zero on top
def wl.pad(+p: Nat, +t: Word(p)) -> {wl(1n+p, Word.shr.pad(p, t)) == S.app(wl(p, t), [False{}]) : List<&2, Bool>}:
  match p:
    case 0n:
      match t:
        case WNil{}:
          {==}
    case 1n+(+q):
      match t:
        case WCon{+b, +r}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{b, z}, wl(1n+q, Word.shr.pad(q, r)), S.app(wl(q, r), [False{}]), wl.pad(q, r))

# shl: c below the word, its top bit dropped
def wl.put(+p: Nat, +c: Bool, +t: Word(p)) -> {wl(p, Word.shl.put(p, c, t)) == tk(p, Con{c, wl(p, t)}) : List<&2, Bool>}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      match t:
        case WCon{+b, +r}:
          Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{c, z}, wl(q, Word.shl.put(q, b, r)), tk(q, Con{b, wl(q, r)}), wl.put(q, b, r))

# the low bit of a word
def hb(+b: Bool, +t: Word(31n)) -> {U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1) == b : Bool}:
  match b:
    case False{}:
      Equal.trans(Bool, U32.is_eq(U32{WCon{False{}, Word.and(31n, t, Word.zero(31n))}}, 1), U32.is_eq(U32{WCon{False{}, Word.zero(31n)}}, 1), False{},
        Equal.cong(Word(31n), Bool, w => U32.is_eq(U32{WCon{False{}, w}}, 1), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, t)), {==})
    case True{}:
      Equal.trans(Bool, U32.is_eq(U32{WCon{True{}, Word.and(31n, t, Word.zero(31n))}}, 1), U32.is_eq(U32{WCon{True{}, Word.zero(31n)}}, 1), True{},
        Equal.cong(Word(31n), Bool, w => U32.is_eq(U32{WCon{True{}, w}}, 1), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, t)), {==})

# S.bitsn reads the word's bits
def bitsn.wu(+k: Nat, +v: U32) -> {S.bitsn(k, v) == tz(k, wu(v)) : List<&2, Bool>}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      match v:
        case U32{WCon{+b, +t}}:
          +X = S.bitsn(j, U32{Word.shr.pad(31n, t)})
          +Y = tz(j, wl(31n, t))
          +e2 = Equal.trans(List<&2, Bool>, X, tz(j, wl(32n, Word.shr.pad(31n, t))), Y, bitsn.wu(j, U32{Word.shr.pad(31n, t)}),
            Equal.trans(List<&2, Bool>, tz(j, wl(32n, Word.shr.pad(31n, t))), tz(j, S.app(wl(31n, t), [False{}])), Y,
              Equal.cong(List<&2, Bool>, List<&2, Bool>, l => tz(j, l), wl(32n, Word.shr.pad(31n, t)), S.app(wl(31n, t), [False{}]), wl.pad(31n, t)),
              tz.snoc(j, wl(31n, t))))
          Equal.trans(List<&2, Bool>, Con{U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1), X}, Con{b, X}, Con{b, Y},
            Equal.cong(Bool, List<&2, Bool>, z => Con{z, X}, U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1), b, hb(b, t)),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{b, r}, X, Y, e2))

def le.up(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_le(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_le(1n+x, 1n) == True{} : Bool}, h)
    case 1n+(+x) 1n+(+y):
      le.up(x, y, h)

# one shl: a zero below the low m bits (m <= 31)
def SL1(+m: Nat, +x: U32, +h: {Nat.is_le(m, 31n) == True{} : Bool}) -> {tz(1n+m, wu(U32.shl(x))) == Con{False{}, tz(m, wu(x))} : List<&2, Bool>}:
  match x:
    case U32{WCon{+b, +t}}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{False{}, r}, tz(m, wl(31n, Word.shl.put(31n, b, t))), tz(m, Con{b, wl(31n, t)}),
        Equal.trans(List<&2, Bool>, tz(m, wl(31n, Word.shl.put(31n, b, t))), tz(m, tk(31n, Con{b, wl(31n, t)})), tz(m, Con{b, wl(31n, t)}),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => tz(m, l), wl(31n, Word.shl.put(31n, b, t)), tk(31n, Con{b, wl(31n, t)}), wl.put(31n, b, t)),
          tz.tk(m, 31n, Con{b, wl(31n, t)}, h)))

# shln by j: j zeros below (j + m <= 32)
def SL(+j: Nat, +m: Nat, +x: U32, +h: {Nat.is_le(Nat.add(j, m), 32n) == True{} : Bool}) -> {tz(Nat.add(j, m), wu(U32.shln(x, j))) == S.app(S.zeros(j), tz(m, wu(x))) : List<&2, Bool>}:
  match j:
    case 0n:
      {==}
    case 1n+(+i):
      +a = Nat.add(i, m)
      Equal.trans(List<&2, Bool>, tz(1n+a, wu(U32.shl(U32.shln(x, i)))), Con{False{}, tz(a, wu(U32.shln(x, i)))}, Con{False{}, S.app(S.zeros(i), tz(m, wu(x)))},
        SL1(a, U32.shln(x, i), h),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{False{}, r}, tz(a, wu(U32.shln(x, i))), S.app(S.zeros(i), tz(m, wu(x))), SL(i, m, x, le.up(a, 31n, h))))

def dbl.lt(+X: Nat, +Y: Nat) -> {Nat.is_lt(Nat.double(X), Nat.double(Y)) == Nat.is_lt(X, Y) : Bool}:
  match X Y:
    case 0n 0n:
      {==}
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      {==}
    case 1n+(+x) 1n+(+y):
      dbl.lt(x, y)

def dbl1.lt(+X: Nat, +Y: Nat, +h: {Nat.is_lt(1n+Nat.double(X), Nat.double(Y)) == True{} : Bool}) -> {Nat.is_lt(X, Y) == True{} : Bool}:
  match X Y:
    case X 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(X, 0n) == True{} : Bool}, h)
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 1n+(+y):
      dbl1.lt(x, y, h)

def dbl.lt1(+X: Nat) -> {Nat.is_lt(Nat.double(X), 1n) == Nat.is_lt(X, 1n) : Bool}:
  match X:
    case 0n:
      {==}
    case 1n+(+y):
      match y:
        case 0n:
          {==}
        case 1n+(+z):
          {==}

# a word below 1 is zeros
def TZ0(+n: Nat, +w: Word(n), +e: Nat, +h: {Nat.is_lt(Word.to_nat(n, w), 1n) == True{} : Bool}) -> {tz(e, wl(n, w)) == S.zeros(e) : List<&2, Bool>}:
  match n:
    case 0n:
      tz.nil(e)
    case 1n+(+p):
      match w:
        case WCon{+b, +t}:
          match b:
            case True{}:
              Arr.C1.Bool.clash.ft({tz(e, wl(1n+p, WCon{True{}, t})) == S.zeros(e) : List<&2, Bool>}, Equal.trans(Bool, False{}, Nat.is_lt(Nat.double(Word.to_nat(p, t)), 0n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Word.to_nat(p, t)), 0n), False{}, lt0(Nat.double(Word.to_nat(p, t)))), h))
            case False{}:
              match e:
                case 0n:
                  {==}
                case 1n+(+f):
                  +h2 = Equal.trans(Bool, Nat.is_lt(Word.to_nat(p, t), 1n), Nat.is_lt(Nat.double(Word.to_nat(p, t)), 1n), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(Word.to_nat(p, t)), 1n), Nat.is_lt(Word.to_nat(p, t), 1n), dbl.lt1(Word.to_nat(p, t))), h)
                  Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{False{}, r}, tz(f, wl(p, t)), S.zeros(f), TZ0(p, t, f, h2))

# a word below 2^l has zeros past bit l
def TB(+l: Nat, +e: Nat, +n: Nat, +w: Word(n), +h: {Nat.is_lt(Word.to_nat(n, w), S.p2(l)) == True{} : Bool}) -> {tz(Nat.add(l, e), wl(n, w)) == S.app(tz(l, wl(n, w)), S.zeros(e)) : List<&2, Bool>}:
  match l:
    case 0n:
      TZ0(n, w, e, h)
    case 1n+(+k):
      match n:
        case 0n:
          Equal.trans(List<&2, Bool>, tz(1n+Nat.add(k, e), []), S.zeros(1n+Nat.add(k, e)), S.app(tz(1n+k, []), S.zeros(e)), tz.nil(1n+Nat.add(k, e)),
            Equal.trans(List<&2, Bool>, S.zeros(Nat.add(1n+k, e)), S.app(S.zeros(1n+k), S.zeros(e)), S.app(tz(1n+k, []), S.zeros(e)), zeros.add(1n+k, e),
              Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, S.zeros(e)), S.zeros(1n+k), tz(1n+k, []), Equal.sym(List<&2, Bool>, tz(1n+k, []), S.zeros(1n+k), tz.nil(1n+k)))))
        case 1n+(+p):
          match w:
            case WCon{+b, +t}:
              match b:
                case False{}:
                  +X = Word.to_nat(p, t)
                  +Y = S.p2(k)
                  +h2 = Equal.trans(Bool, Nat.is_lt(X, Y), Nat.is_lt(Nat.double(X), Nat.double(Y)), True{}, Equal.sym(Bool, Nat.is_lt(Nat.double(X), Nat.double(Y)), Nat.is_lt(X, Y), dbl.lt(X, Y)), h)
                  Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{False{}, r}, tz(Nat.add(k, e), wl(p, t)), S.app(tz(k, wl(p, t)), S.zeros(e)), TB(k, e, p, t, h2))
                case True{}:
                  Equal.cong(List<&2, Bool>, List<&2, Bool>, r => Con{True{}, r}, tz(Nat.add(k, e), wl(p, t)), S.app(tz(k, wl(p, t)), S.zeros(e)), TB(k, e, p, t, dbl1.lt(Word.to_nat(p, t), S.p2(k), h)))

# A code c of l bits with e extra bits x above it, as tb_put_ex writes
# them in one bw_put: the l bits of c, then the e bits of x (l + e <= 32)
def P3(+l: Nat, +e: Nat, +c: U32, +x: U32, +hc: {Nat.is_lt(U32.to_nat(c), S.p2(l)) == True{} : Bool}, +hle: {Nat.is_le(Nat.add(l, e), 32n) == True{} : Bool}) -> {S.bitsn(Nat.add(l, e), U32.or(c, U32.shln(x, l))) == S.app(S.bitsn(l, c), S.bitsn(e, x)) : List<&2, Bool>}:
  match c:
    case U32{+w}:
      +L = Nat.add(l, e)
      +sx = U32.shln(x, l)
      +A = tz(l, wl(32n, w))
      +B = tz(e, wu(x))
      +e0 = Equal.trans(List<&2, Bool>, S.bitsn(L, U32.or(U32{w}, sx)), tz(L, wu(U32.or(U32{w}, sx))), tz(L, lor(wl(32n, w), wu(sx))),
        bitsn.wu(L, U32.or(U32{w}, sx)), Equal.cong(List<&2, Bool>, List<&2, Bool>, r => tz(L, r), wu(U32.or(U32{w}, sx)), lor(wl(32n, w), wu(sx)), wu.or(U32{w}, sx)))
      +e1 = Equal.trans(List<&2, Bool>, tz(L, lor(wl(32n, w), wu(sx))), lor(tz(L, wl(32n, w)), tz(L, wu(sx))), lor(S.app(A, S.zeros(e)), tz(L, wu(sx))),
        tz.lor(L, wl(32n, w), wu(sx)), Equal.cong(List<&2, Bool>, List<&2, Bool>, r => lor(r, tz(L, wu(sx))), tz(L, wl(32n, w)), S.app(A, S.zeros(e)), TB(l, e, 32n, w, hc)))
      +e2 = Equal.trans(List<&2, Bool>, lor(S.app(A, S.zeros(e)), tz(L, wu(sx))), lor(S.app(A, S.zeros(e)), S.app(S.zeros(l), B)), S.app(A, B),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, r => lor(S.app(A, S.zeros(e)), r), tz(L, wu(sx)), S.app(S.zeros(l), B), SL(l, e, x, hle)),
        lor.app(A, B, l, e, tz.len(l, wl(32n, w)), tz.len(e, wu(x))))
      +e3 = Equal.trans(List<&2, Bool>, S.app(A, B), S.app(S.bitsn(l, U32{w}), B), S.app(S.bitsn(l, U32{w}), S.bitsn(e, x)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, r => S.app(r, B), A, S.bitsn(l, U32{w}), Equal.sym(List<&2, Bool>, S.bitsn(l, U32{w}), A, bitsn.wu(l, U32{w}))),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, r => S.app(S.bitsn(l, U32{w}), r), B, S.bitsn(e, x), Equal.sym(List<&2, Bool>, S.bitsn(e, x), B, bitsn.wu(e, x))))
      Equal.trans(List<&2, Bool>, S.bitsn(L, U32.or(U32{w}, sx)), tz(L, lor(wl(32n, w), wu(sx))), S.app(S.bitsn(l, U32{w}), S.bitsn(e, x)), e0,
        Equal.trans(List<&2, Bool>, tz(L, lor(wl(32n, w), wu(sx))), lor(S.app(A, S.zeros(e)), tz(L, wu(sx))), S.app(S.bitsn(l, U32{w}), S.bitsn(e, x)), e1,
          Equal.trans(List<&2, Bool>, lor(S.app(A, S.zeros(e)), tz(L, wu(sx))), S.app(A, B), S.app(S.bitsn(l, U32{w}), S.bitsn(e, x)), e2, e3)))

# Distributivity (for field extraction)
# -------------------------------------

def pad.or(+p: Nat, +a: Word(p), +b: Word(p)) -> {Word.shr.pad(p, Word.or(p, a, b)) == Word.or(1n+p, Word.shr.pad(p, a), Word.shr.pad(p, b)) : Word(1n+p)}:
  match p:
    case 0n:
      match a b:
        case WNil{} WNil{}:
          {==}
    case 1n+(+q):
      match a b:
        case WCon{+x, +s} WCon{+y, +u}:
          Equal.cong(Word(1n+q), Word(2n+q), r => WCon{Bool.or(x, y), r}, Word.shr.pad(q, Word.or(q, s, u)), Word.or(1n+q, Word.shr.pad(q, s), Word.shr.pad(q, u)), pad.or(q, s, u))

def shr.or(+a: U32, +b: U32) -> {U32.shr(U32.or(a, b)) == U32.or(U32.shr(a), U32.shr(b)) : U32}:
  match a b:
    case U32{WCon{+x, +s}} U32{WCon{+y, +u}}:
      Equal.cong(Word(32n), U32, r => U32{r}, Word.shr.pad(31n, Word.or(31n, s, u)), Word.or(32n, Word.shr.pad(31n, s), Word.shr.pad(31n, u)), pad.or(31n, s, u))

def shrn.or(+a: U32, +b: U32, +k: Nat) -> {U32.shrn(U32.or(a, b), k) == U32.or(U32.shrn(a, k), U32.shrn(b, k)) : U32}:
  match k:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.trans(U32, U32.shr(U32.shrn(U32.or(a, b), j)), U32.shr(U32.or(U32.shrn(a, j), U32.shrn(b, j))), U32.or(U32.shr(U32.shrn(a, j)), U32.shr(U32.shrn(b, j))),
        Equal.cong(U32, U32, r => U32.shr(r), U32.shrn(U32.or(a, b), j), U32.or(U32.shrn(a, j), U32.shrn(b, j)), shrn.or(a, b, j)),
        shr.or(U32.shrn(a, j), U32.shrn(b, j)))

def bdist(+x: Bool, +y: Bool, +z: Bool) -> {Bool.and(Bool.or(x, y), z) == Bool.or(Bool.and(x, z), Bool.and(y, z)) : Bool}:
  match x y z:
    case False{} False{} False{}:
      {==}
    case False{} False{} True{}:
      {==}
    case False{} True{} False{}:
      {==}
    case False{} True{} True{}:
      {==}
    case True{} False{} False{}:
      {==}
    case True{} False{} True{}:
      {==}
    case True{} True{} False{}:
      {==}
    case True{} True{} True{}:
      {==}

def and.or.w(+n: Nat, +a: Word(n), +b: Word(n), +m: Word(n)) -> {Word.and(n, Word.or(n, a, b), m) == Word.or(n, Word.and(n, a, m), Word.and(n, b, m)) : Word(n)}:
  match n:
    case 0n:
      match a b m:
        case WNil{} WNil{} WNil{}:
          {==}
    case 1n+(+p):
      match a b m:
        case WCon{+x, +s} WCon{+y, +u} WCon{+z, +v}:
          +T = Word.and(p, Word.or(p, s, u), v)
          Equal.trans(Word(1n+p), WCon{Bool.and(Bool.or(x, y), z), T}, WCon{Bool.or(Bool.and(x, z), Bool.and(y, z)), T}, WCon{Bool.or(Bool.and(x, z), Bool.and(y, z)), Word.or(p, Word.and(p, s, v), Word.and(p, u, v))},
            Equal.cong(Bool, Word(1n+p), q => WCon{q, T}, Bool.and(Bool.or(x, y), z), Bool.or(Bool.and(x, z), Bool.and(y, z)), bdist(x, y, z)),
            Equal.cong(Word(p), Word(1n+p), r => WCon{Bool.or(Bool.and(x, z), Bool.and(y, z)), r}, T, Word.or(p, Word.and(p, s, v), Word.and(p, u, v)), and.or.w(p, s, u, v)))

def and.or(+a: U32, +b: U32, +m: U32) -> {U32.and(U32.or(a, b), m) == U32.or(U32.and(a, m), U32.and(b, m)) : U32}:
  match a b m:
    case U32{+x} U32{+y} U32{+z}:
      Equal.cong(Word(32n), U32, r => U32{r}, Word.and(32n, Word.or(32n, x, y), z), Word.or(32n, Word.and(32n, x, z), Word.and(32n, y, z)), and.or.w(32n, x, y, z))

def or0l.w(+n: Nat, +w: Word(n)) -> {Word.or(n, Word.zero(n), w) == w : Word(n)}:
  match n:
    case 0n:
      match w:
        case WNil{}:
          {==}
    case 1n+(+p):
      match w:
        case WCon{+x, +s}:
          Equal.cong(Word(p), Word(1n+p), r => WCon{x, r}, Word.or(p, Word.zero(p), s), s, or0l.w(p, s))

def or0l(+v: U32) -> {U32.or(0, v) == v : U32}:
  match v:
    case U32{+w}:
      Equal.cong(Word(32n), U32, r => U32{r}, Word.or(32n, Word.zero(32n), w), w, or0l.w(32n, w))

def or0r(+v: U32) -> {U32.or(v, 0) == v : U32}:
  match v:
    case U32{+w}:
      Equal.cong(Word(32n), U32, r => U32{r}, Word.or(32n, w, Word.zero(32n)), w, Bits.or_zero(32n, w))
