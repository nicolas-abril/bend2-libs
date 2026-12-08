# A U32 as its 32 bits, least significant first: bitsn is a take of them,
# and or, shln and shrn are list operations (PROOF-PLAN.md, Writer layer).
import Base
import ../../proof-kit/bits.bend as Bits
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Lt0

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

# List algebra
# ------------

def npred(+n: Nat) -> Nat:
  match n:
    case 0n:
      0n
    case 1n+m:
      m

def clash0(-A: Type, +k: Nat, e: {0n == 1n+k : Nat}) -> A:
  Arr.C1.Bool.clash.tf(A, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+k, e))

def take.len(+n: Nat, +xs: List<&2, Bool>, h: {Nat.is_lt(S.blen(xs), n) == False{} : Bool}) -> {S.blen(take(n, xs)) == n : Nat}:
  match n xs:
    case 0n xs:
      {==}
    case 1n+(+j) Nil{}:
      Arr.C1.Bool.clash.tf({S.blen(take(1n+j, [])) == 1n+j : Nat}, h)
    case 1n+(+j) Con{+a, +t}:
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(take(j, t)), j, take.len(j, t, h))

def zeros.len(+n: Nat) -> {S.blen(S.zeros(n)) == n : Nat}:
  match n:
    case 0n:
      {==}
    case 1n+(+j):
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.zeros(j)), j, zeros.len(j))

def take.drop(+n: Nat, +xs: List<&2, Bool>) -> {S.app(take(n, xs), drop(n, xs)) == xs : List<&2, Bool>}:
  match n xs:
    case 0n xs:
      {==}
    case 1n+(+j) Nil{}:
      {==}
    case 1n+(+j) Con{+a, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{a, l}, S.app(take(j, t), drop(j, t)), t, take.drop(j, t))

# take past a prefix of length n
def take.app2(+n: Nat, +m: Nat, +xs: List<&2, Bool>, +ys: List<&2, Bool>, +hx: {S.blen(xs) == n : Nat}) -> {take(Nat.add(n, m), S.app(xs, ys)) == S.app(xs, take(m, ys)) : List<&2, Bool>}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n Con{+a, +t}:
      clash0({take(Nat.add(0n, m), S.app(Con{a, t}, ys)) == S.app(Con{a, t}, take(m, ys)) : List<&2, Bool>}, S.blen(t), Equal.sym(Nat, 1n+S.blen(t), 0n, hx))
    case 1n+(+j) Nil{}:
      clash0({take(Nat.add(1n+j, m), S.app([], ys)) == S.app([], take(m, ys)) : List<&2, Bool>}, j, hx)
    case 1n+(+j) Con{+a, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{a, l}, take(Nat.add(j, m), S.app(t, ys)), S.app(t, take(m, ys)), take.app2(j, m, t, ys, Equal.cong(Nat, Nat, z => npred(z), S.blen(Con{a, t}), 1n+j, hx)))

def drop.app2(+n: Nat, +m: Nat, +xs: List<&2, Bool>, +ys: List<&2, Bool>, +hx: {S.blen(xs) == n : Nat}) -> {drop(Nat.add(n, m), S.app(xs, ys)) == drop(m, ys) : List<&2, Bool>}:
  match n xs:
    case 0n Nil{}:
      {==}
    case 0n Con{+a, +t}:
      clash0({drop(Nat.add(0n, m), S.app(Con{a, t}, ys)) == drop(m, ys) : List<&2, Bool>}, S.blen(t), Equal.sym(Nat, 1n+S.blen(t), 0n, hx))
    case 1n+(+j) Nil{}:
      clash0({drop(Nat.add(1n+j, m), S.app([], ys)) == drop(m, ys) : List<&2, Bool>}, j, hx)
    case 1n+(+j) Con{+a, +t}:
      drop.app2(j, m, t, ys, Equal.cong(Nat, Nat, z => npred(z), S.blen(Con{a, t}), 1n+j, hx))

def zor.app(+n: Nat, +a: List<&2, Bool>, +b: List<&2, Bool>, +x: List<&2, Bool>, +y: List<&2, Bool>, +ha: {S.blen(a) == n : Nat}, +hx: {S.blen(x) == n : Nat}) -> {zor(S.app(a, b), S.app(x, y)) == S.app(zor(a, x), zor(b, y)) : List<&2, Bool>}:
  match n a x:
    case 0n Nil{} Nil{}:
      {==}
    case 0n Con{+p, +s} x:
      clash0({zor(S.app(Con{p, s}, b), S.app(x, y)) == S.app(zor(Con{p, s}, x), zor(b, y)) : List<&2, Bool>}, S.blen(s), Equal.sym(Nat, 1n+S.blen(s), 0n, ha))
    case 0n Nil{} Con{+q, +t}:
      clash0({zor(S.app([], b), S.app(Con{q, t}, y)) == S.app(zor([], Con{q, t}), zor(b, y)) : List<&2, Bool>}, S.blen(t), Equal.sym(Nat, 1n+S.blen(t), 0n, hx))
    case 1n+(+j) Nil{} x:
      clash0({zor(S.app([], b), S.app(x, y)) == S.app(zor([], x), zor(b, y)) : List<&2, Bool>}, j, ha)
    case 1n+(+j) Con{+p, +s} Nil{}:
      clash0({zor(S.app(Con{p, s}, b), S.app([], y)) == S.app(zor(Con{p, s}, []), zor(b, y)) : List<&2, Bool>}, j, hx)
    case 1n+(+j) Con{+p, +s} Con{+q, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{Bool.or(p, q), l}, zor(S.app(s, b), S.app(t, y)), S.app(zor(s, t), zor(b, y)), zor.app(j, s, b, t, y, Equal.cong(Nat, Nat, z => npred(z), S.blen(Con{p, s}), 1n+j, ha), Equal.cong(Nat, Nat, z => npred(z), S.blen(Con{q, t}), 1n+j, hx)))

# or with zeros
def zor.zr(+a: List<&2, Bool>) -> {zor(a, S.zeros(S.blen(a))) == a : List<&2, Bool>}:
  match a:
    case Nil{}:
      {==}
    case Con{True{}, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{True{}, l}, zor(t, S.zeros(S.blen(t))), t, zor.zr(t))
    case Con{False{}, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, zor(t, S.zeros(S.blen(t))), t, zor.zr(t))

def zor.zl(+n: Nat, +b: List<&2, Bool>, +hb: {S.blen(b) == n : Nat}) -> {zor(S.zeros(n), b) == b : List<&2, Bool>}:
  match n b:
    case 0n Nil{}:
      {==}
    case 0n Con{+q, +t}:
      clash0({zor(S.zeros(0n), Con{q, t}) == Con{q, t} : List<&2, Bool>}, S.blen(t), Equal.sym(Nat, 1n+S.blen(t), 0n, hb))
    case 1n+(+j) Nil{}:
      clash0({zor(S.zeros(1n+j), []) == [] : List<&2, Bool>}, j, hb)
    case 1n+(+j) Con{+q, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{q, l}, zor(S.zeros(j), t), t, zor.zl(j, t, Equal.cong(Nat, Nat, z => npred(z), S.blen(Con{q, t}), 1n+j, hb)))

def take.take2(+j: Nat, +e: Nat, +L: List<&2, Bool>) -> {take(j, take(Nat.add(j, e), L)) == take(j, L) : List<&2, Bool>}:
  match j L:
    case 0n L:
      {==}
    case 1n+(+i) Nil{}:
      {==}
    case 1n+(+i) Con{+a, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{a, l}, take(i, take(Nat.add(i, e), t)), take(i, t), take.take2(i, e, t))

def take.nil(+e: Nat) -> {take(e, []) == [] : List<&2, Bool>}:
  match e:
    case 0n:
      {==}
    case 1n+f:
      {==}

def drop.take2(+j: Nat, +e: Nat, +L: List<&2, Bool>) -> {drop(j, take(Nat.add(j, e), L)) == take(e, drop(j, L)) : List<&2, Bool>}:
  match j L:
    case 0n L:
      {==}
    case 1n+(+i) Nil{}:
      Equal.sym(List<&2, Bool>, take(e, []), [], take.nil(e))
    case 1n+(+i) Con{+a, +t}:
      drop.take2(i, e, t)

def take.zeros(+m: Nat, +e: Nat) -> {take(m, S.zeros(Nat.add(m, e))) == S.zeros(m) : List<&2, Bool>}:
  match m:
    case 0n:
      {==}
    case 1n+(+i):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, take(i, S.zeros(Nat.add(i, e))), S.zeros(i), take.zeros(i, e))

def app.zeros(+a: Nat, +b: Nat) -> {S.app(S.zeros(a), S.zeros(b)) == S.zeros(Nat.add(a, b)) : List<&2, Bool>}:
  match a:
    case 0n:
      {==}
    case 1n+(+i):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{False{}, l}, S.app(S.zeros(i), S.zeros(b)), S.zeros(Nat.add(i, b)), app.zeros(i, b))

def le.add.go(+c: Nat, +e: Nat) -> {Nat.is_lt(Nat.add(c, e), c) == False{} : Bool}:
  match c:
    case 0n:
      Lt0.lt0(e)
    case 1n+(+i):
      le.add.go(i, e)

# c + e = n: c <= n
def le.add(+c: Nat, +e: Nat, +n: Nat, +h: {Nat.add(c, e) == n : Nat}) -> {Nat.is_lt(n, c) == False{} : Bool}:
  %h : {Nat.is_lt(_, c) == False{} : Bool}
  le.add.go(c, e)

def ub.len.lt(+x: U32, +c: Nat, +h: {Nat.is_lt(32n, c) == False{} : Bool}) -> {Nat.is_lt(S.blen(ub(x)), c) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(S.blen(ub(x)), c), Nat.is_lt(32n, c), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, c), S.blen(ub(x)), 32n, ub.len(x)), h)

# a value with no bits from c on, ORed with v shifted to c
def or.bits(+buf: U32, +v: U32, +c: Nat, +e: Nat, +he: {Nat.add(c, e) == 32n : Nat}, +hz: {drop(c, ub(buf)) == S.zeros(e) : List<&2, Bool>}) -> {ub(U32.or(buf, U32.shln(v, c))) == S.app(take(c, ub(buf)), take(e, ub(v))) : List<&2, Bool>}:
  +Wb = ub(buf)
  +Wv = ub(v)
  +A = take(c, Wb)
  +hc = le.add(c, e, 32n, he)
  +hcom = Equal.trans(Nat, Nat.add(e, c), Nat.add(c, e), 32n, Arr.C4.Nat.add_comm(e, c), he)
  +lA = take.len(c, Wb, ub.len.lt(buf, c, hc))
  +lB = take.len(e, Wv, ub.len.lt(v, e, le.add(e, c, 32n, hcom)))
  +eb = Equal.trans(List<&2, Bool>, Wb, S.app(A, drop(c, Wb)), S.app(A, S.zeros(e)), Equal.sym(List<&2, Bool>, S.app(A, drop(c, Wb)), Wb, take.drop(c, Wb)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(A, l), drop(c, Wb), S.zeros(e), hz))
  +es = Equal.trans(List<&2, Bool>, ub(U32.shln(v, c)), take(32n, S.app(S.zeros(c), Wv)), S.app(S.zeros(c), take(e, Wv)), ub.shln(v, c),
    Equal.trans(List<&2, Bool>, take(32n, S.app(S.zeros(c), Wv)), take(Nat.add(c, e), S.app(S.zeros(c), Wv)), S.app(S.zeros(c), take(e, Wv)), Equal.cong(Nat, List<&2, Bool>, z => take(z, S.app(S.zeros(c), Wv)), 32n, Nat.add(c, e), Equal.sym(Nat, Nat.add(c, e), 32n, he)), take.app2(c, e, S.zeros(c), Wv, zeros.len(c))))
  +e1 = Equal.trans(List<&2, Bool>, ub(U32.or(buf, U32.shln(v, c))), zor(Wb, ub(U32.shln(v, c))), zor(S.app(A, S.zeros(e)), S.app(S.zeros(c), take(e, Wv))), ub.or(buf, U32.shln(v, c)),
    Equal.trans(List<&2, Bool>, zor(Wb, ub(U32.shln(v, c))), zor(S.app(A, S.zeros(e)), ub(U32.shln(v, c))), zor(S.app(A, S.zeros(e)), S.app(S.zeros(c), take(e, Wv))), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => zor(l, ub(U32.shln(v, c))), Wb, S.app(A, S.zeros(e)), eb), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => zor(S.app(A, S.zeros(e)), l), ub(U32.shln(v, c)), S.app(S.zeros(c), take(e, Wv)), es)))
  +e2 = zor.app(c, A, S.zeros(e), S.zeros(c), take(e, Wv), lA, zeros.len(c))
  +zr = Equal.trans(List<&2, Bool>, zor(A, S.zeros(c)), zor(A, S.zeros(S.blen(A))), A, Equal.cong(Nat, List<&2, Bool>, z => zor(A, S.zeros(z)), c, S.blen(A), Equal.sym(Nat, S.blen(A), c, lA)), zor.zr(A))
  +zl = zor.zl(e, take(e, Wv), lB)
  +e3 = Equal.trans(List<&2, Bool>, S.app(zor(A, S.zeros(c)), zor(S.zeros(e), take(e, Wv))), S.app(A, zor(S.zeros(e), take(e, Wv))), S.app(A, take(e, Wv)), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(l, zor(S.zeros(e), take(e, Wv))), zor(A, S.zeros(c)), A, zr), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(A, l), zor(S.zeros(e), take(e, Wv)), take(e, Wv), zl))
  Equal.trans(List<&2, Bool>, ub(U32.or(buf, U32.shln(v, c))), zor(S.app(A, S.zeros(e)), S.app(S.zeros(c), take(e, Wv))), S.app(A, take(e, Wv)), e1, Equal.trans(List<&2, Bool>, zor(S.app(A, S.zeros(e)), S.app(S.zeros(c), take(e, Wv))), S.app(zor(A, S.zeros(c)), zor(S.zeros(e), take(e, Wv))), S.app(A, take(e, Wv)), e2, e3))

def app.nil(+xs: List<&2, Bool>) -> {S.app(xs, []) == xs : List<&2, Bool>}:
  match xs:
    case Nil{}:
      {==}
    case Con{+a, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{a, l}, S.app(t, []), t, app.nil(t))

# i < 1 + (i + e)
def lt.addr(+i: Nat, +e: Nat) -> {Nat.is_lt(i, 1n+Nat.add(i, e)) == True{} : Bool}:
  match i:
    case 0n:
      {==}
    case 1n+(+j):
      lt.addr(j, e)

# the bits bw_put leaves: the old c, then k of v
def put.bits(+buf: U32, +v: U32, +c: Nat, +k: Nat, +f: Nat, +h32: {Nat.add(c, Nat.add(k, f)) == 32n : Nat}, +hz: {drop(c, ub(buf)) == S.zeros(Nat.add(k, f)) : List<&2, Bool>}) -> {take(Nat.add(c, k), ub(U32.or(buf, U32.shln(v, c)))) == S.app(take(c, ub(buf)), take(k, ub(v))) : List<&2, Bool>}:
  +e = Nat.add(k, f)
  +ob = or.bits(buf, v, c, e, h32, hz)
  +lA = take.len(c, ub(buf), ub.len.lt(buf, c, le.add(c, e, 32n, h32)))
  Equal.trans(List<&2, Bool>, take(Nat.add(c, k), ub(U32.or(buf, U32.shln(v, c)))), take(Nat.add(c, k), S.app(take(c, ub(buf)), take(e, ub(v)))), S.app(take(c, ub(buf)), take(k, ub(v))),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => take(Nat.add(c, k), l), ub(U32.or(buf, U32.shln(v, c))), S.app(take(c, ub(buf)), take(e, ub(v))), ob),
    Equal.trans(List<&2, Bool>, take(Nat.add(c, k), S.app(take(c, ub(buf)), take(e, ub(v)))), S.app(take(c, ub(buf)), take(k, take(e, ub(v)))), S.app(take(c, ub(buf)), take(k, ub(v))),
      take.app2(c, k, take(c, ub(buf)), take(e, ub(v)), lA),
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(take(c, ub(buf)), l), take(k, take(e, ub(v))), take(k, ub(v)), take.take2(k, f, ub(v)))))

# and nothing past them, when v has nothing past k
def put.zero(+buf: U32, +v: U32, +c: Nat, +k: Nat, +f: Nat, +h32: {Nat.add(c, Nat.add(k, f)) == 32n : Nat}, +hz: {drop(c, ub(buf)) == S.zeros(Nat.add(k, f)) : List<&2, Bool>}, +hv: {drop(k, ub(v)) == S.zeros(Nat.add(f, c)) : List<&2, Bool>}) -> {drop(Nat.add(c, k), ub(U32.or(buf, U32.shln(v, c)))) == S.zeros(f) : List<&2, Bool>}:
  +e = Nat.add(k, f)
  +ob = or.bits(buf, v, c, e, h32, hz)
  +lA = take.len(c, ub(buf), ub.len.lt(buf, c, le.add(c, e, 32n, h32)))
  Equal.trans(List<&2, Bool>, drop(Nat.add(c, k), ub(U32.or(buf, U32.shln(v, c)))), drop(Nat.add(c, k), S.app(take(c, ub(buf)), take(e, ub(v)))), S.zeros(f),
    Equal.cong(List<&2, Bool>, List<&2, Bool>, l => drop(Nat.add(c, k), l), ub(U32.or(buf, U32.shln(v, c))), S.app(take(c, ub(buf)), take(e, ub(v))), ob),
    Equal.trans(List<&2, Bool>, drop(Nat.add(c, k), S.app(take(c, ub(buf)), take(e, ub(v)))), drop(k, take(e, ub(v))), S.zeros(f), drop.app2(c, k, take(c, ub(buf)), take(e, ub(v)), lA),
      Equal.trans(List<&2, Bool>, drop(k, take(e, ub(v))), take(f, drop(k, ub(v))), S.zeros(f), drop.take2(k, f, ub(v)),
        Equal.trans(List<&2, Bool>, take(f, drop(k, ub(v))), take(f, S.zeros(Nat.add(f, c))), S.zeros(f), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => take(f, l), drop(k, ub(v)), S.zeros(Nat.add(f, c)), hv), take.zeros(f, c)))))

# shifting right by c drops c bits and pads zeros
def ub.shrn(+x: U32, +c: Nat, +e: Nat, +he: {Nat.add(c, e) == 32n : Nat}) -> {ub(U32.shrn(x, c)) == S.app(drop(c, ub(x)), S.zeros(c)) : List<&2, Bool>}:
  match c:
    case 0n:
      Equal.sym(List<&2, Bool>, S.app(ub(x), []), ub(x), app.nil(ub(x)))
    case 1n+(+i):
      +W = ub(x)
      +he2 = Equal.trans(Nat, Nat.add(i, 1n+e), 1n+Nat.add(i, e), 32n, Arr.C4.Nat.add_succ(i, e), he)
      +Y = U32.shrn(x, i)
      +ih = ub.shrn(x, i, 1n+e, he2)
      +hlt = Equal.trans(Bool, Nat.is_lt(i, S.blen(W)), Nat.is_lt(i, 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(i, z), S.blen(W), 32n, ub.len(x)), Equal.trans(Bool, Nat.is_lt(i, 32n), Nat.is_lt(i, 1n+Nat.add(i, e)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(i, z), 32n, 1n+Nat.add(i, e), Equal.sym(Nat, 1n+Nat.add(i, e), 32n, he)), lt.addr(i, e)))
      +dc = drop.cons(i, W, hlt)
      +D1 = drop(1n+i, W)
      +b = nthb(i, W)
      +e1 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => drop(1n, S.app(l, [False{}])), ub(Y), S.app(drop(i, W), S.zeros(i)), ih)
      +e2 = Equal.cong(List<&2, Bool>, List<&2, Bool>, l => drop(1n, S.app(S.app(l, S.zeros(i)), [False{}])), drop(i, W), Con{b, D1}, dc)
      +e3 = Equal.trans(List<&2, Bool>, S.app(S.app(D1, S.zeros(i)), [False{}]), S.app(D1, S.app(S.zeros(i), [False{}])), S.app(D1, S.zeros(1n+i)), app.assoc(D1, S.zeros(i), [False{}]), Equal.cong(List<&2, Bool>, List<&2, Bool>, l => S.app(D1, l), S.app(S.zeros(i), [False{}]), S.zeros(1n+i), zeros.snoc(i)))
      Equal.trans(List<&2, Bool>, ub(U32.shr(Y)), drop(1n, S.app(ub(Y), [False{}])), S.app(D1, S.zeros(1n+i)), ub.shr(Y),
        Equal.trans(List<&2, Bool>, drop(1n, S.app(ub(Y), [False{}])), drop(1n, S.app(S.app(drop(i, W), S.zeros(i)), [False{}])), S.app(D1, S.zeros(1n+i)), e1,
          Equal.trans(List<&2, Bool>, drop(1n, S.app(S.app(drop(i, W), S.zeros(i)), [False{}])), S.app(S.app(D1, S.zeros(i)), [False{}]), S.app(D1, S.zeros(1n+i)), e2, e3)))

def drop.nil(+g: Nat) -> {drop(g, []) == [] : List<&2, Bool>}:
  match g:
    case 0n:
      {==}
    case 1n+f:
      {==}

def take.split(+e: Nat, +g: Nat, +W: List<&2, Bool>) -> {S.app(take(e, W), take(g, drop(e, W))) == take(Nat.add(e, g), W) : List<&2, Bool>}:
  match e W:
    case 0n W:
      {==}
    case 1n+(+i) Nil{}:
      take.nil(g)
    case 1n+(+i) Con{+a, +t}:
      Equal.cong(List<&2, Bool>, List<&2, Bool>, l => Con{a, l}, S.app(take(i, t), take(g, drop(i, t))), take(Nat.add(i, g), t), take.split(i, g, t))

def drop.drop(+e: Nat, +g: Nat, +W: List<&2, Bool>) -> {drop(g, drop(e, W)) == drop(Nat.add(e, g), W) : List<&2, Bool>}:
  match e W:
    case 0n W:
      {==}
    case 1n+(+i) Nil{}:
      drop.nil(g)
    case 1n+(+i) Con{+a, +t}:
      drop.drop(i, g, t)

def drop.app.s(+g: Nat, +xs: List<&2, Bool>, +ys: List<&2, Bool>, h: {Nat.is_lt(S.blen(xs), g) == False{} : Bool}) -> {drop(g, S.app(xs, ys)) == S.app(drop(g, xs), ys) : List<&2, Bool>}:
  match g xs:
    case 0n xs:
      {==}
    case 1n+(+j) Nil{}:
      Arr.C1.Bool.clash.tf({drop(1n+j, ys) == S.app(drop(1n+j, []), ys) : List<&2, Bool>}, h)
    case 1n+(+j) Con{+a, +t}:
      drop.app.s(j, t, ys, h)

def drop.len(+e: Nat, +c: Nat, +W: List<&2, Bool>, +h: {S.blen(W) == Nat.add(e, c) : Nat}) -> {S.blen(drop(e, W)) == c : Nat}:
  match e W:
    case 0n W:
      h
    case 1n+(+i) Nil{}:
      clash0({S.blen(drop(1n+i, [])) == c : Nat}, Nat.add(i, c), h)
    case 1n+(+i) Con{+a, +t}:
      drop.len(i, c, t, Equal.cong(Nat, Nat, z => npred(z), S.blen(Con{a, t}), 1n+Nat.add(i, c), h))
