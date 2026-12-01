# A U32 as its 32 bits, least significant first: bitsn is a take of them,
# and or, shln and shrn are list operations (PROOF-PLAN.md, Writer layer).
import Base
import ./bits.bend as Bits
import ./spec.bend as S
import ./array.bend as Arr
import ./packed.bend as Lt0

def wbits(+n: Nat, +w: Word(n)) -> List<&2, Bool>:
  match n w:
    case 0n w:
      []
    case 1n+(+p) WCon{+x, +t}:
      Con{x, wbits(p, t)}

def uw(+x: U32) -> Word(32n):
  match x:
    case U32{+w}:
      w

# the bits of a U32
def ub(+x: U32) -> List<&2, Bool>:
  wbits(32n, uw(x))

def take(+k: Nat, +xs: List<&2, Bool>) -> List<&2, Bool>:
  match k xs:
    case 0n xs:
      []
    case 1n+(+j) Nil{}:
      []
    case 1n+(+j) Con{+h, +t}:
      Con{h, take(j, t)}

def drop(+k: Nat, +xs: List<&2, Bool>) -> List<&2, Bool>:
  match k xs:
    case 0n xs:
      xs
    case 1n+(+j) Nil{}:
      []
    case 1n+(+j) Con{+h, +t}:
      drop(j, t)

def zor(+xs: List<&2, Bool>, +ys: List<&2, Bool>) -> List<&2, Bool>:
  match xs ys:
    case Nil{} ys:
      ys
    case Con{+a, +s} Nil{}:
      Con{a, s}
    case Con{+a, +s} Con{+b, +t}:
      Con{Bool.or(a, b), zor(s, t)}

# Words
# -----

def wbits.len(+n: Nat, +w: Word(n)) -> {S.blen(wbits(n, w)) == n : Nat}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(wbits(p, t)), p, wbits.len(p, t))

def wbits.or(+n: Nat, +a: Word(n), +b: Word(n)) -> {wbits(n, Word.or(n, a, b)) == zor(wbits(n, a), wbits(n, b)) : List<&2, Bool>}:
  match n a b:
    case 0n WNil{} WNil{}:
      {==}
    case 1n+(+p) WCon{+x, +s} WCon{+y, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{Bool.or(x, y), l}, wbits(p, Word.or(p, s, t)), zor(wbits(p, s), wbits(p, t)), wbits.or(p, s, t))

def wbits.pad(+p: Nat, +t: Word(p)) -> {wbits(1n+p, Word.shr.pad(p, t)) == S.app(wbits(p, t), [False{}]) : List<&2, Bool>}:
  match p t:
    case 0n WNil{}:
      {==}
    case 1n+(+q) WCon{+b, +s}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{b, l}, wbits(1n+q, Word.shr.pad(q, s)), S.app(wbits(q, s), [False{}]), wbits.pad(q, s))

def wbits.put(+p: Nat, +c: Bool, +t: Word(p)) -> {wbits(p, Word.shl.put(p, c, t)) == take(p, Con{c, wbits(p, t)}) : List<&2, Bool>}:
  match p t:
    case 0n WNil{}:
      {==}
    case 1n+(+q) WCon{+b, +s}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{c, l}, wbits(q, Word.shl.put(q, b, s)), take(q, Con{b, wbits(q, s)}), wbits.put(q, b, s))

def wbits.shl(+n: Nat, +w: Word(n)) -> {wbits(n, Word.shl(n, w)) == take(n, Con{False{}, wbits(n, w)}) : List<&2, Bool>}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, wbits(p, Word.shl.put(p, b, t)), take(p, Con{b, wbits(p, t)}), wbits.put(p, b, t))

def wbits.shr(+n: Nat, +w: Word(n)) -> {wbits(n, Word.shr(n, w)) == drop(1n, S.app(wbits(n, w), [False{}])) : List<&2, Bool>}:
  match n w:
    case 0n WNil{}:
      {==}
    case 1n+(+p) WCon{+b, +t}:
      wbits.pad(p, t)

# Lists
# -----

def take.take(+m: Nat, +L: List<&2, Bool>) -> {take(m, take(1n+m, L)) == take(m, L) : List<&2, Bool>}:
  match m L:
    case 0n L:
      {==}
    case 1n+(+j) Nil{}:
      {==}
    case 1n+(+j) Con{+h, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{h, l}, take(j, take(1n+j, t)), take(j, t), take.take(j, t))

def take.cons.take(+n: Nat, +a: Bool, +L: List<&2, Bool>) -> {take(n, Con{a, take(n, L)}) == take(n, Con{a, L}) : List<&2, Bool>}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{a, l}, take(m, take(1n+m, L)), take(m, L), take.take(m, L))

def take.app(+k: Nat, +xs: List<&2, Bool>, +ys: List<&2, Bool>, h: {Nat.is_lt(S.blen(xs), k) == False{} : Bool}) -> {take(k, S.app(xs, ys)) == take(k, xs) : List<&2, Bool>}:
  match k xs:
    case 0n xs:
      {==}
    case 1n+(+j) Nil{}:
      Arr.C1.Bool.clash.tf({take(1n+j, ys) == [] : List<&2, Bool>}, h)
    case 1n+(+j) Con{+a, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{a, l}, take(j, S.app(t, ys)), take(j, t), take.app(j, t, ys, h))

def app.assoc(+xs: List<&2, Bool>, +ys: List<&2, Bool>, +zs: List<&2, Bool>) -> {S.app(S.app(xs, ys), zs) == S.app(xs, S.app(ys, zs)) : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{a, l}, S.app(S.app(t, ys), zs), S.app(t, S.app(ys, zs)), app.assoc(t, ys, zs))

def zeros.snoc(+c: Nat) -> {S.app(S.zeros(c), [False{}]) == S.zeros(1n+c) : List<&2, Bool>}:
  match c:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, S.app(S.zeros(j), [False{}]), S.zeros(1n+j), zeros.snoc(j))

# the k-th bit, False past the end
def nthb(+k: Nat, +xs: List<&2, Bool>) -> Bool:
  match k xs:
    case k Nil{}:
      False{}
    case 0n Con{+h, +t}:
      h
    case 1n+(+j) Con{+h, +t}:
      nthb(j, t)

def drop.cons(+c: Nat, +xs: List<&2, Bool>, h: {Nat.is_lt(c, S.blen(xs)) == True{} : Bool}) -> {drop(c, xs) == Con{nthb(c, xs), drop(1n+c, xs)} : List<&2, Bool>}:
  match c xs:
    case c Nil{}:
      Arr.C1.Bool.clash.tf({drop(c, []) == Con{nthb(c, []), drop(1n+c, [])} : List<&2, Bool>}, Equal.trans(Bool, True{}, Nat.is_lt(c, 0n), False{}, Equal.sym(Bool, Nat.is_lt(c, 0n), True{}, h), Lt0.lt0(c)))
    case 0n Con{+a, +t}:
      {==}
    case 1n+(+j) Con{+a, +t}:
      drop.cons(j, t, h)

def take.all(+n: Nat, +xs: List<&2, Bool>, h: {Nat.is_lt(n, S.blen(xs)) == False{} : Bool}) -> {take(n, xs) == xs : List<&2, Bool>}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 1n+(+j) Nil{}:
      {==}
    case 0n Con{+a, +t}:
      Arr.C1.Bool.clash.tf({take(0n, Con{a, t}) == Con{a, t} : List<&2, Bool>}, h)
    case 1n+(+j) Con{+a, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{a, l}, take(j, t), t, take.all(j, t, h))

# bit 0 of U32{b, ..} is b
def bit0(+b: Bool, +t: Word(31n)) -> {U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1) == b : Bool}:
  match b:
    case True{}:
      Equal.cong(Word(31n), Bool, z => U32.is_eq(U32{WCon{True{}, z}}, 1), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, t))
    case False{}:
      Equal.cong(Word(31n), Bool, z => U32.is_eq(U32{WCon{False{}, z}}, 1), Word.and(31n, t, Word.zero(31n)), Word.zero(31n), Bits.and_zero(31n, t))

# bitsn reads the U32's bits, then zeros
def bitsn.ub(+k: Nat, +x: U32) -> {S.bitsn(k, x) == take(k, S.app(ub(x), S.zeros(k))) : List<&2, Bool>}:
  match k x:
    case 0n x:
      {==}
    case 1n+(+j) U32{WCon{+b, +t}}:
      +W = wbits(31n, t)
      +ih = bitsn.ub(j, U32{Word.shr.pad(31n, t)})
      +e1 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => take(j, S.app(l, S.zeros(j))), wbits(32n, Word.shr.pad(31n, t)), S.app(W, [False{}]), wbits.pad(31n, t))
      +e2 = Equal.trans(List<&2, Bool>, S.app(S.app(W, [False{}]), S.zeros(j)), S.app(W, S.app([False{}], S.zeros(j))), S.app(W, S.zeros(1n+j)), app.assoc(W, [False{}], S.zeros(j)), {==})
      +e3 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => take(j, l), S.app(S.app(W, [False{}]), S.zeros(j)), S.app(W, S.zeros(1n+j)), e2)
      +tl = Equal.trans(List<&2, Bool>, S.bitsn(j, U32{Word.shr.pad(31n, t)}), take(j, S.app(wbits(32n, Word.shr.pad(31n, t)), S.zeros(j))), take(j, S.app(W, S.zeros(1n+j))), ih, Equal.trans(List<&2, Bool>, take(j, S.app(wbits(32n, Word.shr.pad(31n, t)), S.zeros(j))), take(j, S.app(S.app(W, [False{}]), S.zeros(j))), take(j, S.app(W, S.zeros(1n+j))), e1, e3))
      Equal.trans(List<&2, Bool>, Con{U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1), S.bitsn(j, U32{Word.shr.pad(31n, t)})}, Con{b, S.bitsn(j, U32{Word.shr.pad(31n, t)})}, Con{b, take(j, S.app(W, S.zeros(1n+j)))},
        Equal.cong(Bool, List<&2, Bool>, z => Con{z, S.bitsn(j, U32{Word.shr.pad(31n, t)})}, U32.is_eq(U32.and(U32{WCon{b, t}}, 1), 1), b, bit0(b, t)),
        Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{b, l}, S.bitsn(j, U32{Word.shr.pad(31n, t)}), take(j, S.app(W, S.zeros(1n+j))), tl))

def ub.len(+x: U32) -> {S.blen(ub(x)) == 32n : Nat}:
  match x:
    case U32{+w}:
      wbits.len(32n, w)

# for k <= 32, bitsn is a take of the bits
def bitsn.take(+k: Nat, +x: U32, +hk: {Nat.is_lt(32n, k) == False{} : Bool}) -> {S.bitsn(k, x) == take(k, ub(x)) : List<&2, Bool>}:
  +hl = Equal.trans(Bool, Nat.is_lt(S.blen(ub(x)), k), Nat.is_lt(32n, k), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, k), S.blen(ub(x)), 32n, ub.len(x)), hk)
  Equal.trans(List<&2, Bool>, S.bitsn(k, x), take(k, S.app(ub(x), S.zeros(k))), take(k, ub(x)), bitsn.ub(k, x), take.app(k, ub(x), S.zeros(k), hl))

def ub.or(+a: U32, +b: U32) -> {ub(U32.or(a, b)) == zor(ub(a), ub(b)) : List<&2, Bool>}:
  match a b:
    case U32{+x} U32{+y}:
      wbits.or(32n, x, y)

def ub.shl(+x: U32) -> {ub(U32.shl(x)) == take(32n, Con{False{}, ub(x)}) : List<&2, Bool>}:
  match x:
    case U32{+w}:
      wbits.shl(32n, w)

def ub.shr(+x: U32) -> {ub(U32.shr(x)) == drop(1n, S.app(ub(x), [False{}])) : List<&2, Bool>}:
  match x:
    case U32{+w}:
      wbits.shr(32n, w)

def ub.shln(+x: U32, +c: Nat) -> {ub(U32.shln(x, c)) == take(32n, S.app(S.zeros(c), ub(x))) : List<&2, Bool>}:
  match c:
    case 0n:
      Equal.sym(List<&2, Bool>, take(32n, ub(x)), ub(x), take.all(32n, ub(x), Equal.cong(Nat, Bool, z => Nat.is_lt(32n, z), S.blen(ub(x)), 32n, ub.len(x))))
    case 1n+(+j):
      +Y = U32.shln(x, j)
      Equal.trans(List<&2, Bool>, ub(U32.shl(Y)), take(32n, Con{False{}, ub(Y)}), take(32n, Con{False{}, S.app(S.zeros(j), ub(x))}), ub.shl(Y),
        Equal.trans(List<&2, Bool>, take(32n, Con{False{}, ub(Y)}), take(32n, Con{False{}, take(32n, S.app(S.zeros(j), ub(x)))}), take(32n, Con{False{}, S.app(S.zeros(j), ub(x))}),
          Equal.cong(List<&2, Bool>, List<&2, Bool>, l => take(32n, Con{False{}, l}), ub(Y), take(32n, S.app(S.zeros(j), ub(x))), ub.shln(x, j)),
          take.cons.take(32n, False{}, S.app(S.zeros(j), ub(x)))))
