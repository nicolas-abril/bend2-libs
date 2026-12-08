# Huffman layer, the decoder's tables: offsets, symbols in canonical order,
# the canonical walk and the fast table, against spec.bend's codes.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr
import ./hmath.bend as H
import ./hbits.bend as B
import ./hcnt.bend as K
import ./henc.bend as E
import ../../proof-kit/divmod.bend as DM
import ../../proof-kit/packed.bend as Pk
import ../deflate.bend as D

# Offsets: how many live symbols have a shorter code
# ---------------------------------------------------

def osc(+l: List<&2, Nat>, +j: Nat) -> Nat:
  match l:
    case Nil{}:
      0n
    case Con{+h, +t}:
      Nat.add(H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, j))), osc(t, j))

def ix(+h: Nat, +x: Nat) -> Nat:
  Bool.pick(Nat, Nat.is_eq(h, x), 1n, 0n)

def ind3.z(+g: Nat) -> {H.pk(Bool.and(Nat.is_lt(0n, 2n+g), Nat.is_lt(2n+g, 2n))) == Nat.add(H.pk(Bool.and(Nat.is_lt(0n, 2n+g), Nat.is_lt(2n+g, 1n))), ix(2n+g, 1n)) : Nat}:
  %Equal.sym(Bool, Nat.is_lt(g, 0n), False{}, Arr.V.Lt.no0(g)) : {H.pk(_) == 0n : Nat}
  {==}

# [0 < h < 2 + m] = [0 < h < 1 + m] + [h = 1 + m]
def ind3(+h: Nat, +m: Nat) -> {H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 2n+m))) == Nat.add(H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 1n+m))), ix(h, 1n+m)) : Nat}:
  match h m:
    case 0n m:
      {==}
    case 1n 0n:
      {==}
    case 1n 1n+(+k):
      {==}
    case 2n+(+g) 0n:
      ind3.z(g)
    case 2n+(+g) 1n+(+k):
      ind3(1n+g, k)

# osc(l, 2 + m) = osc(l, 1 + m) + hcount(l, 1 + m)
def os.step(+l: List<&2, Nat>, +m: Nat) -> {osc(l, 2n+m) == Nat.add(osc(l, 1n+m), S.hcnt(l, S.lenl(l), 1n+m)) : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      +A = H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 1n+m)))
      +I = ix(h, 1n+m)
      +O = osc(t, 1n+m)
      +Hc = S.hcnt(t, S.lenl(t), 1n+m)
      Equal.trans(Nat, Nat.add(H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 2n+m))), osc(t, 2n+m)), Nat.add(Nat.add(A, I), Nat.add(O, Hc)), Nat.add(Nat.add(A, O), Nat.add(I, Hc)),
        Equal.trans(Nat, Nat.add(H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 2n+m))), osc(t, 2n+m)), Nat.add(Nat.add(A, I), osc(t, 2n+m)), Nat.add(Nat.add(A, I), Nat.add(O, Hc)),
          Equal.cong(Nat, Nat, z => Nat.add(z, osc(t, 2n+m)), H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 2n+m))), Nat.add(A, I), ind3(h, m)),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.add(A, I), z), osc(t, 2n+m), Nat.add(O, Hc), os.step(t, m))),
        Arr.C4.Nat.add_swap(A, I, O, Hc))

def os.one1(+h: Nat, +t: List<&2, Nat>, +e: {osc(t, 1n) == 0n : Nat}) -> {Nat.add(H.pk(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, 1n))), osc(t, 1n)) == 0n : Nat}:
  match h:
    case 0n:
      e
    case 1n+(+k):
      %Equal.sym(Bool, Nat.is_lt(k, 0n), False{}, Arr.V.Lt.no0(k)) : {Nat.add(H.pk(_), osc(t, 1n)) == 0n : Nat}
      e

def succ.no(+l: Nat) -> {Nat.is_lt(1n+l, l) == False{} : Bool}:
  match l:
    case 0n:
      {==}
    case 1n+(+k):
      succ.no(k)

def os.le1(b: Bool, +n: Nat, +o: Nat, +h: {Nat.is_lt(n, o) == False{} : Bool}) -> {Nat.is_lt(1n+n, Nat.add(H.pk(b), o)) == False{} : Bool}:
  match b:
    case True{}:
      h
    case False{}:
      H.le.trans(o, n, 1n+n, h, succ.no(n))

def os.one(+l: List<&2, Nat>) -> {osc(l, 1n) == 0n : Nat}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      os.one1(h, t, os.one(t))

def os.le(+l: List<&2, Nat>, +j: Nat) -> {Nat.is_lt(S.lenl(l), osc(l, j)) == False{} : Bool}:
  match l:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      os.le1(Bool.and(Nat.is_lt(0n, h), Nat.is_lt(h, j)), S.lenl(t), osc(t, j), os.le(t, j))

# The walk's arithmetic
# ---------------------

def U(+k: Nat, +x: Nat) -> Nat:
  Arr.C4.Nat.up(k, x)

# up is linear: 2^k (1 + R) = 2^k R + 2^k
def ulin(+k: Nat, +R: Nat) -> {U(k, 1n+R) == Nat.add(U(k, R), U(k, 1n)) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.add(R, 1n), 1n+R, Arr.BP.add.one(R))
    case 1n+(+q):
      Equal.trans(Nat, Nat.double(U(q, 1n+R)), Nat.double(Nat.add(U(q, R), U(q, 1n))), Nat.add(Nat.double(U(q, R)), Nat.double(U(q, 1n))),
        Equal.cong(Nat, Nat, z => Nat.double(z), U(q, 1n+R), Nat.add(U(q, R), U(q, 1n)), ulin(q, R)),
        Arr.C4.Nat.double_add(U(q, R), U(q, 1n)))

# a <= b: 2^k a <= 2^k b
def up.le(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(U(k, b), U(k, a)) == False{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(Nat.double(U(q, b)), Nat.double(U(q, a))), Nat.is_lt(U(q, b), U(q, a)), False{}, Arr.BP.dbl.lt(U(q, b), U(q, a)), up.le(q, a, b, h))

def nh.k(c: Bool, +k: Nat, +R: Nat, +r: Nat, +W: Nat, +ec: {Nat.is_lt(R, W) == c : Bool}, +hr: {Nat.is_lt(r, U(k, 1n)) == True{} : Bool}, +hc: {Nat.is_lt(Nat.add(U(k, R), r), U(k, W)) == False{} : Bool}) -> {Nat.is_lt(R, W) == False{} : Bool}:
  match c:
    case False{}:
      ec
    case True{}:
      +l1 = Equal.trans(Bool, Nat.is_lt(Nat.add(U(k, R), r), Nat.add(U(k, R), U(k, 1n))), Nat.is_lt(r, U(k, 1n)), True{}, Arr.V.Lt.sh(U(k, R), r, U(k, 1n)), hr)
      +l2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U(k, R), r), U(k, 1n+R)), Nat.is_lt(Nat.add(U(k, R), r), Nat.add(U(k, R), U(k, 1n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(U(k, R), r), z), U(k, 1n+R), Nat.add(U(k, R), U(k, 1n)), ulin(k, R)), l1)
      +l3 = up.le(k, 1n+R, W, H.lt.le(R, W, ec))
      +l4 = H.lt.le.trans(Nat.add(U(k, R), r), U(k, 1n+R), U(k, W), l2, l3)
      Arr.C1.Bool.clash.tf({Nat.is_lt(R, W) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(Nat.add(U(k, R), r), U(k, W)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(U(k, R), r), U(k, W)), True{}, l4), hc))

# a value 2^k R + r (r < 2^k) not below 2^k W has R not below W
def NH(+k: Nat, +R: Nat, +r: Nat, +W: Nat, +hr: {Nat.is_lt(r, U(k, 1n)) == True{} : Bool}, +hc: {Nat.is_lt(Nat.add(U(k, R), r), U(k, W)) == False{} : Bool}) -> {Nat.is_lt(R, W) == False{} : Bool}:
  nh.k(Nat.is_lt(R, W), k, R, r, W, {==}, hr, hc)

# bit i of x (a Nat), and the first j bits read most significant first
def hj(i: Nat, +x: Nat) -> Nat:
  match i:
    case 0n:
      x
    case 1n+(+k):
      B.half(hj(k, x))

def rv(j: Nat, +x: Nat) -> Nat:
  match j:
    case 0n:
      0n
    case 1n+(+i):
      B.bup(B.odd(hj(i, x)), rv(i, x))

# bits j .. j + k - 1, most significant first
def rvf(k: Nat, +j: Nat, +x: Nat) -> Nat:
  match k:
    case 0n:
      0n
    case 1n+(+q):
      B.bup(B.odd(hj(Nat.add(q, j), x)), rvf(q, j, x))

def bupadd(b: Bool, +X: Nat, +Y: Nat) -> {B.bup(b, Nat.add(X, Y)) == Nat.add(Nat.double(X), B.bup(b, Y)) : Nat}:
  match b:
    case False{}:
      Arr.C4.Nat.double_add(X, Y)
    case True{}:
      Equal.trans(Nat, 1n+Nat.double(Nat.add(X, Y)), 1n+Nat.add(Nat.double(X), Nat.double(Y)), Nat.add(Nat.double(X), 1n+Nat.double(Y)),
        Equal.cong(Nat, Nat, z => 1n+z, Nat.double(Nat.add(X, Y)), Nat.add(Nat.double(X), Nat.double(Y)), Arr.C4.Nat.double_add(X, Y)),
        Equal.sym(Nat, Nat.add(Nat.double(X), 1n+Nat.double(Y)), 1n+Nat.add(Nat.double(X), Nat.double(Y)), Arr.C4.Nat.add_succ(Nat.double(X), Nat.double(Y))))

# the first k + j bits: the first j shifted up k, then the next k
def rvp(k: Nat, +j: Nat, +x: Nat) -> {rv(Nat.add(k, j), x) == Nat.add(U(k, rv(j, x)), rvf(k, j, x)) : Nat}:
  match k:
    case 0n:
      Equal.sym(Nat, Nat.add(rv(j, x), 0n), rv(j, x), Arr.C4.Nat.add_zero(rv(j, x)))
    case 1n+(+q):
      +b = B.odd(hj(Nat.add(q, j), x))
      Equal.trans(Nat, B.bup(b, rv(Nat.add(q, j), x)), B.bup(b, Nat.add(U(q, rv(j, x)), rvf(q, j, x))), Nat.add(U(1n+q, rv(j, x)), B.bup(b, rvf(q, j, x))),
        Equal.cong(Nat, Nat, z => B.bup(b, z), rv(Nat.add(q, j), x), Nat.add(U(q, rv(j, x)), rvf(q, j, x)), rvp(q, j, x)),
        bupadd(b, U(q, rv(j, x)), rvf(q, j, x)))

def rvf.lt(k: Nat, +j: Nat, +x: Nat) -> {Nat.is_lt(rvf(k, j, x), U(k, 1n)) == True{} : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      B.bup.lt(B.odd(hj(Nat.add(q, j), x)), rvf(q, j, x), U(q, 1n), rvf.lt(q, j, x))

# a code longer than j is at least 2^(L - j) Wd(j)
def CLB(+l: List<&2, Nat>, +s: Nat, +k: Nat, +j: Nat, +hL: {S.nth(l, s) == 1n+Nat.add(k, j) : Nat}) -> {Nat.is_lt(S.hcode(l, s), U(1n+k, H.Wd(l, j))) == False{} : Bool}:
  +m = Nat.add(k, j)
  +hf = S.hfirst(l, 1n+m)
  +rk = S.hcnt(l, s, 1n+m)
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, z), S.hcnt(l, s, z)), S.nth(l, s), 1n+m, hL)
  +g1 = H.dbl.le(U(k, H.Wd(l, j)), H.Wd(l, m), H.W.grow(l, k, j))
  +g2 = Equal.trans(Bool, Nat.is_lt(hf, U(1n+k, H.Wd(l, j))), Nat.is_lt(Nat.double(H.Wd(l, m)), U(1n+k, H.Wd(l, j))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U(1n+k, H.Wd(l, j))), hf, Nat.double(H.Wd(l, m)), H.F.eq(l, m)), g1)
  +g3 = H.le.trans(U(1n+k, H.Wd(l, j)), hf, Nat.add(hf, rk), g2, Arr.V.Ge.add(hf, rk))
  Equal.trans(Bool, Nat.is_lt(S.hcode(l, s), U(1n+k, H.Wd(l, j))), Nat.is_lt(Nat.add(hf, rk), U(1n+k, H.Wd(l, j))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U(1n+k, H.Wd(l, j))), S.hcode(l, s), Nat.add(hf, rk), e1), g3)

# no early hit: when the first L bits of x read s's code, the first j < L
# bits read at least Wd(j)
def NOHIT(+l: List<&2, Nat>, +s: Nat, +k: Nat, +j: Nat, +x: Nat, +hL: {S.nth(l, s) == 1n+Nat.add(k, j) : Nat}, +hc: {rv(1n+Nat.add(k, j), x) == S.hcode(l, s) : Nat}) -> {Nat.is_lt(rv(j, x), H.Wd(l, j)) == False{} : Bool}:
  +W = H.Wd(l, j)
  +e = Equal.trans(Nat, Nat.add(U(1n+k, rv(j, x)), rvf(1n+k, j, x)), rv(1n+Nat.add(k, j), x), S.hcode(l, s), Equal.sym(Nat, rv(Nat.add(1n+k, j), x), Nat.add(U(1n+k, rv(j, x)), rvf(1n+k, j, x)), rvp(1n+k, j, x)), hc)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U(1n+k, rv(j, x)), rvf(1n+k, j, x)), U(1n+k, W)), Nat.is_lt(S.hcode(l, s), U(1n+k, W)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U(1n+k, W)), Nat.add(U(1n+k, rv(j, x)), rvf(1n+k, j, x)), S.hcode(l, s), e), CLB(l, s, k, j, hL))
  NH(1n+k, rv(j, x), rvf(1n+k, j, x), W, rvf.lt(1n+k, j, x), h2)

# The buffer's bits as a code
# ---------------------------

def bup.s(b: Bool, +a: Nat) -> {B.bup(b, 1n+a) == 2n+B.bup(b, a) : Nat}:
  match b:
    case False{}:
      {==}
    case True{}:
      {==}

def bup.half(+c: Nat) -> {B.bup(B.odd(c), B.half(c)) == c : Nat}:
  match c:
    case 0n:
      {==}
    case 1n:
      {==}
    case 2n+(+y):
      Equal.trans(Nat, B.bup(B.odd(y), 1n+B.half(y)), 2n+B.bup(B.odd(y), B.half(y)), 2n+y, bup.s(B.odd(y), B.half(y)), Equal.cong(Nat, Nat, z => 2n+z, B.bup(B.odd(y), B.half(y)), y, bup.half(y)))

def hj.half(q: Nat, +X: Nat) -> {hj(q, B.half(X)) == B.half(hj(q, X)) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.cong(Nat, Nat, z => B.half(z), hj(k, B.half(X)), B.half(hj(k, X)), hj.half(k, X))

def lsb.split(p: Nat, +m: Nat, +X: Nat) -> {B.lsb(Nat.add(p, m), X) == S.app(B.lsb(p, X), B.lsb(m, hj(p, X))) : List<&2, Bool>}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(List<&2, Bool>, List<&2, Bool>, z => Con{B.odd(X), z}, B.lsb(Nat.add(q, m), B.half(X)), S.app(B.lsb(q, B.half(X)), B.lsb(m, hj(1n+q, X))),
        Equal.trans(List<&2, Bool>, B.lsb(Nat.add(q, m), B.half(X)), S.app(B.lsb(q, B.half(X)), B.lsb(m, hj(q, B.half(X)))), S.app(B.lsb(q, B.half(X)), B.lsb(m, hj(1n+q, X))),
          lsb.split(q, m, B.half(X)),
          Equal.cong(Nat, List<&2, Bool>, z => S.app(B.lsb(q, B.half(X)), B.lsb(m, z)), hj(q, B.half(X)), hj(1n+q, X), hj.half(q, X))))

def prd(+z: Nat) -> Nat:
  match z:
    case 0n:
      0n
    case 1n+(+k):
      k

def hdb(+l: List<&2, Bool>) -> Bool:
  match l:
    case Nil{}:
      False{}
    case Con{+h, +t}:
      h

def tlb(+l: List<&2, Bool>) -> List<&2, Bool>:
  match l:
    case Nil{}:
      []
    case Con{+h, +t}:
      t

# equal-length fronts of equal lists: the backs are equal
def ai2(+xs: List<&2, Bool>, +ys: List<&2, Bool>, +as: List<&2, Bool>, +bs: List<&2, Bool>, +hl: {S.blen(xs) == S.blen(ys) : Nat}, +e: {S.app(xs, as) == S.app(ys, bs) : List<&2, Bool>}) -> {as == bs : List<&2, Bool>}:
  match xs ys:
    case Nil{} Nil{}:
      e
    case Nil{} Con{+y, +yt}:
      Arr.C1.Bool.clash.tf({as == bs : List<&2, Bool>}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 0n, 1n+S.blen(yt), hl))
    case Con{+x, +xt} Nil{}:
      Arr.C1.Bool.clash.ft({as == bs : List<&2, Bool>}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 0n), 1n+S.blen(xt), 0n, hl))
    case Con{+x, +xt} Con{+y, +yt}:
      ai2(xt, yt, as, bs, Equal.cong(Nat, Nat, z => prd(z), 1n+S.blen(xt), 1n+S.blen(yt), hl), Equal.cong(List<&2, Bool>, List<&2, Bool>, z => tlb(z), Con{x, S.app(xt, as)}, Con{y, S.app(yt, bs)}, e))

def blen.lsb(p: Nat, +X: Nat) -> {S.blen(B.lsb(p, X)) == p : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => 1n+z, S.blen(B.lsb(q, B.half(X))), q, blen.lsb(q, B.half(X)))

def bl.pick(b: Bool, +xs: List<&2, Bool>, +ys: List<&2, Bool>, +n: Nat, +hx: {S.blen(xs) == n : Nat}, +hy: {S.blen(ys) == n : Nat}) -> {S.blen(Bool.pick(List<&2, Bool>, b, xs, ys)) == n : Nat}:
  match b:
    case True{}:
      hx
    case False{}:
      hy

def blen.msb(p: Nat, +c: Nat) -> {S.blen(S.msb(p, c)) == p : Nat}:
  match p:
    case 0n:
      {==}
    case 1n+(+q):
      bl.pick(Nat.is_lt(c, S.p2(q)), Con{False{}, S.msb(q, c)}, Con{True{}, S.msb(q, Nat.sub(c, S.p2(q)))}, 1n+q,
        Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.msb(q, c)), q, blen.msb(q, c)),
        Equal.cong(Nat, Nat, z => 1n+z, S.blen(S.msb(q, Nat.sub(c, S.p2(q)))), q, blen.msb(q, Nat.sub(c, S.p2(q)))))

def lt1.z(+c: Nat, +h: {Nat.is_lt(c, 1n) == True{} : Bool}) -> {0n == c : Nat}:
  match c:
    case 0n:
      {==}
    case 1n+(+y):
      Arr.C1.Bool.clash.ft({0n == 1n+y : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(y, 0n), True{}, Equal.sym(Bool, Nat.is_lt(y, 0n), False{}, Arr.V.Lt.no0(y)), h))

# the first n bits of x, when they are c's code bits, read c
def RVL(n: Nat, +k: Nat, +X: Nat, +c: Nat, +rest: List<&2, Bool>, +hc: {Nat.is_lt(c, S.p2(n)) == True{} : Bool}, +h: {B.lsb(Nat.add(n, k), X) == S.app(S.msb(n, c), rest) : List<&2, Bool>}) -> {rv(n, X) == c : Nat}:
  match n:
    case 0n:
      lt1.z(c, hc)
    case 1n+(+p):
      +hc2 = B.half.lt(c, S.p2(p), hc)
      +ms = B.msb.snoc(p, c, hc, Nat.is_lt(c, S.p2(p)), {==})
      +e1 = Equal.trans(List<&2, Bool>, B.lsb(Nat.add(p, 1n+k), X), B.lsb(Nat.add(1n+p, k), X), S.app(S.msb(p, B.half(c)), Con{B.odd(c), rest}),
        Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, X), Nat.add(p, 1n+k), 1n+Nat.add(p, k), Arr.C4.Nat.add_succ(p, k)),
        Equal.trans(List<&2, Bool>, B.lsb(Nat.add(1n+p, k), X), S.app(S.msb(1n+p, c), rest), S.app(S.msb(p, B.half(c)), Con{B.odd(c), rest}), h,
          Equal.trans(List<&2, Bool>, S.app(S.msb(1n+p, c), rest), S.app(S.app(S.msb(p, B.half(c)), [B.odd(c)]), rest), S.app(S.msb(p, B.half(c)), Con{B.odd(c), rest}),
            Equal.cong(List<&2, Bool>, List<&2, Bool>, z => S.app(z, rest), S.msb(1n+p, c), S.app(S.msb(p, B.half(c)), [B.odd(c)]), ms),
            Equal.sym(List<&2, Bool>, S.app(S.msb(p, B.half(c)), Con{B.odd(c), rest}), S.app(S.app(S.msb(p, B.half(c)), [B.odd(c)]), rest), B.app.snoc(S.msb(p, B.half(c)), B.odd(c), rest)))))
      +e2 = Equal.trans(List<&2, Bool>, S.app(B.lsb(p, X), B.lsb(1n+k, hj(p, X))), B.lsb(Nat.add(p, 1n+k), X), S.app(S.msb(p, B.half(c)), Con{B.odd(c), rest}), Equal.sym(List<&2, Bool>, B.lsb(Nat.add(p, 1n+k), X), S.app(B.lsb(p, X), B.lsb(1n+k, hj(p, X))), lsb.split(p, 1n+k, X)), e1)
      +hl = Equal.trans(Nat, S.blen(B.lsb(p, X)), p, S.blen(S.msb(p, B.half(c))), blen.lsb(p, X), Equal.sym(Nat, S.blen(S.msb(p, B.half(c))), p, blen.msb(p, B.half(c))))
      +tl = ai2(B.lsb(p, X), S.msb(p, B.half(c)), B.lsb(1n+k, hj(p, X)), Con{B.odd(c), rest}, hl, e2)
      +eb = Equal.cong(List<&2, Bool>, Bool, z => hdb(z), B.lsb(1n+k, hj(p, X)), Con{B.odd(c), rest}, tl)
      +ih = RVL(p, 1n+k, X, B.half(c), Con{B.odd(c), rest}, hc2, e1)
      Equal.trans(Nat, B.bup(B.odd(hj(p, X)), rv(p, X)), B.bup(B.odd(c), B.half(c)), c,
        Equal.trans(Nat, B.bup(B.odd(hj(p, X)), rv(p, X)), B.bup(B.odd(c), rv(p, X)), B.bup(B.odd(c), B.half(c)), Equal.cong(Bool, Nat, z => B.bup(z, rv(p, X)), B.odd(hj(p, X)), B.odd(c), eb), Equal.cong(Nat, Nat, z => B.bup(B.odd(c), z), rv(p, X), B.half(c), ih)),
        bup.half(c))

# The walk's U32 steps
# --------------------

def shrn.hj(+buf: U32, j: Nat) -> {U32.to_nat(U32.shrn(buf, j)) == hj(j, U32.to_nat(buf)) : Nat}:
  match j:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, U32.to_nat(U32.shrn(U32.shrn(buf, p), 1n)), B.half(U32.to_nat(U32.shrn(buf, p))), B.half(hj(p, U32.to_nat(buf))), B.U.half(U32.shrn(buf, p)),
        Equal.cong(Nat, Nat, z => B.half(z), U32.to_nat(U32.shrn(buf, p)), hj(p, U32.to_nat(buf)), shrn.hj(buf, p)))

def rv.lt(j: Nat, +X: Nat) -> {Nat.is_lt(rv(j, X), S.p2(j)) == True{} : Bool}:
  match j:
    case 0n:
      {==}
    case 1n+(+i):
      B.bup.lt(B.odd(hj(i, X)), rv(i, X), S.p2(i), rv.lt(i, X))

# code | ((buf >> j) & 1), the code so far shifted up: the first 1 + j bits
def c2.ok(+cp: U32, +buf: U32, +j: Nat, +hcp: {U32.to_nat(cp) == rv(j, U32.to_nat(buf)) : Nat}, +hj31: {Nat.is_lt(j, 31n) == True{} : Bool}) -> {U32.to_nat(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, j), 1))) == rv(1n+j, U32.to_nat(buf)) : Nat}:
  +X = U32.to_nat(buf)
  +hl = Equal.trans(Bool, Nat.is_lt(U32.to_nat(cp), S.p2(j)), Nat.is_lt(rv(j, X), S.p2(j)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, S.p2(j)), U32.to_nat(cp), rv(j, X), hcp), rv.lt(j, X))
  +pu = B.U.push(cp, U32.shrn(buf, j), B.toH(U32.to_nat(cp), j, hl, hj31))
  Equal.trans(Nat, U32.to_nat(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, j), 1))), B.bup(B.odd(U32.to_nat(U32.shrn(buf, j))), U32.to_nat(cp)), rv(1n+j, X), pu,
    Equal.trans(Nat, B.bup(B.odd(U32.to_nat(U32.shrn(buf, j))), U32.to_nat(cp)), B.bup(B.odd(hj(j, X)), U32.to_nat(cp)), rv(1n+j, X),
      Equal.cong(Nat, Nat, z => B.bup(B.odd(z), U32.to_nat(cp)), U32.to_nat(U32.shrn(buf, j)), hj(j, X), shrn.hj(buf, j)),
      Equal.cong(Nat, Nat, z => B.bup(B.odd(hj(j, X)), z), U32.to_nat(cp), rv(j, X), hcp)))

# The walk's state as Data
# ------------------------

type Wm is Data:
  Wm{len: U32, code: U32, first: U32, index: U32, at: U32, hit: Bool}

# hl_step over counts mirrored by C
def wst(+C: Arr.D.BT, +buf: U32, +len: U32, +code: U32, +first: U32, +index: U32) -> Wm:
  +cc = Arr.AR.A.at(4n, C, U32.to_nat((len + 1 : U32)))
  +code2 = (code .|. (U32.shrn(buf, U32.to_nat(len)) .&. 1) : U32)
  Wm{(len + 1 : U32), (code2 << 1n : U32), ((first + cc) << 1n : U32), (index + cc : U32), (index + (code2 - first) : U32), U32.is_lt((code2 - first : U32), cc)}

def wlp(f: Nat, +C: Arr.D.BT, +buf: U32, +w: Wm) -> Wm:
  match f:
    case 0n:
      w
    case 1n+(+p):
      match w:
        case Wm{+len, +code, +first, +index, +at, +hit}:
          match hit:
            case True{}:
              Wm{len, code, first, index, at, True{}}
            case False{}:
              wlp(p, C, buf, wst(C, buf, len, code, first, index))

def realw(+C: Arr.D.BT, +buf: U32, +w: Wm) -> D.Hl:
  match w:
    case Wm{+len, +code, +first, +index, +at, +hit}:
      D.Hl{Arr.AR.toArr(C), buf, len, code, first, index, at, hit}

# the reads the walk makes stay in the counts array
def wok(f: Nat, +C: Arr.D.BT, +buf: U32, +w: Wm) -> Bool:
  match f:
    case 0n:
      True{}
    case 1n+(+p):
      match w:
        case Wm{+len, +code, +first, +index, +at, +hit}:
          match hit:
            case True{}:
              True{}
            case False{}:
              Bool.and(Nat.is_lt(U32.to_nat((len + 1 : U32)), 16n), wok(p, C, buf, wst(C, buf, len, code, first, index)))

def WL(f: Nat, +C: Arr.D.BT, +hC: {Arr.AR.perf(4n, C) == True{} : Bool}, +buf: U32, +w: Wm, +hok: {wok(f, C, buf, w) == True{} : Bool}) -> {D.hl_loop(f, realw(C, buf, w)) == realw(C, buf, wlp(f, C, buf, w)) : D.Hl}:
  match f w:
    case 0n w:
      {==}
    case 1n+(+p) Wm{+len, +code, +first, +index, +at, +hit}:
      match hit:
        case True{}:
          {==}
        case False{}:
          +W2 = wst(C, buf, len, code, first, index)
          +hi = Arr.BP.and.l(Nat.is_lt(U32.to_nat((len + 1 : U32)), 16n), wok(p, C, buf, W2), hok)
          +g = Arr.AR.get.ok(4n, Arr.AR.toArr(C), C, {==}, hC, {==}, (len + 1 : U32), hi)
          +ih = WL(p, C, hC, buf, W2, Arr.BP.and.r(Nat.is_lt(U32.to_nat((len + 1 : U32)), 16n), wok(p, C, buf, W2), hok))
          Equal.trans(D.Hl, D.hl_loop(p, D.hl_step(Array.get(U32, Arr.AR.toArr(C), (len + 1 : U32)), buf, len, code, first, index)), D.hl_loop(p, realw(C, buf, W2)), realw(C, buf, wlp(p, C, buf, W2)),
            Equal.cong(Array<U32> & U32, D.Hl, r => D.hl_loop(p, D.hl_step(r, buf, len, code, first, index)), Array.get(U32, Arr.AR.toArr(C), (len + 1 : U32)), (Arr.AR.toArr(C), Arr.AR.A.at(4n, C, U32.to_nat((len + 1 : U32)))), g),
            ih)


# The walk's values, one step
# ---------------------------

def u.lt(+a: U32, +b: U32) -> {U32.is_lt(a, b) == Nat.is_lt(U32.to_nat(a), U32.to_nat(b)) : Bool}:
  Equal.cong(Cmp, Bool, c => Cmp.is_lt(c), U32.cmp(a, b), Nat.cmp(U32.to_nat(a), U32.to_nat(b)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(a), U32.to_nat(b)), U32.cmp(a, b), Arr.BP.U.cmp(a, b)))

def len1(+lenU: U32, +j: Nat, +hlen: {U32.to_nat(lenU) == j : Nat}, +h: {Nat.is_lt(j, 15n) == True{} : Bool}) -> {U32.to_nat((lenU + 1 : U32)) == 1n+j : Nat}:
  K.inc(4n, {==}, lenU, j, hlen, Arr.BP.lt.trans(j, 15n, Arr.AR.P2(4n), h, {==}))

def cc.ok(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +lenU: U32, +j: Nat, +hlen: {U32.to_nat(lenU) == j : Nat}, +h: {Nat.is_lt(j, 15n) == True{} : Bool}) -> {U32.to_nat(Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))) == S.hcount(l, 1n+j) : Nat}:
  Equal.trans(Nat, U32.to_nat(Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))), U32.to_nat(Arr.AR.A.at(4n, K.Cz(l), 1n+j)), S.hcount(l, 1n+j),
    Equal.cong(Nat, Nat, z => U32.to_nat(Arr.AR.A.at(4n, K.Cz(l), z)), U32.to_nat((lenU + 1 : U32)), 1n+j, len1(lenU, j, hlen, h)),
    K.Cz.at(d0, hd0, l, hl, hn, 1n+j, h))

def cg.ok(+cp: U32, +buf: U32, +lenU: U32, +j: Nat, +hlen: {U32.to_nat(lenU) == j : Nat}, +hcp: {U32.to_nat(cp) == rv(j, U32.to_nat(buf)) : Nat}, +h31: {Nat.is_lt(j, 31n) == True{} : Bool}) -> {U32.to_nat(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1))) == rv(1n+j, U32.to_nat(buf)) : Nat}:
  Equal.trans(Nat, U32.to_nat(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1))), U32.to_nat(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, j), 1))), rv(1n+j, U32.to_nat(buf)),
    Equal.cong(Nat, Nat, z => U32.to_nat(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, z), 1))), U32.to_nat(lenU), j, hlen),
    c2.ok(cp, buf, j, hcp, h31))

def fi.ok(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +lenU: U32, +j: Nat, +hlen: {U32.to_nat(lenU) == j : Nat}, +h: {Nat.is_lt(1n+j, 15n) == True{} : Bool}, +first: U32, +hfi: {U32.to_nat(first) == S.hfirst(l, 1n+j) : Nat}) -> {U32.to_nat(((first + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))) << 1n : U32)) == S.hfirst(l, 2n+j) : Nat}:
  +hj = Arr.BP.lt.trans(j, 1n+j, 15n, H.lt.self0(j), h)
  Equal.trans(Nat, U32.to_nat(((first + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))) << 1n : U32)), U32.to_nat(((first + Arr.AR.A.at(4n, K.Cz(l), 1n+j)) << 1n : U32)), S.hfirst(l, 2n+j),
    Equal.cong(Nat, Nat, z => U32.to_nat(((first + Arr.AR.A.at(4n, K.Cz(l), z)) << 1n : U32)), U32.to_nat((lenU + 1 : U32)), 1n+j, len1(lenU, j, hlen, hj)),
    E.cd.ok(d0, hd0, l, P, hP, hv, hn, 1n+j, h, first, hfi))

# below lenl < 2^d0 < 2^32
def b32(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +x: Nat, +n: Nat, +hx: {Nat.is_lt(n, x) == False{} : Bool}, +hn: {Nat.is_lt(n, Arr.AR.P2(d0)) == True{} : Bool}) -> {Nat.is_lt(x, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Arr.BP.lt.trans(x, Arr.AR.P2(d0), Arr.C4.Nat.up(32n, 1n), Arr.BP.le.lt.trans(x, n, Arr.AR.P2(d0), hx, hn), K.p2.up(d0, 32n, hd0))

def ix.ok(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hl: {S.all_le15(l) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +lenU: U32, +j: Nat, +hlen: {U32.to_nat(lenU) == j : Nat}, +h: {Nat.is_lt(j, 15n) == True{} : Bool}, +index: U32, +hix: {U32.to_nat(index) == osc(l, 1n+j) : Nat}) -> {U32.to_nat((index + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32)) == osc(l, 2n+j) : Nat}:
  +cc = Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))
  +es = Equal.trans(Nat, Nat.add(U32.to_nat(index), U32.to_nat(cc)), Nat.add(osc(l, 1n+j), S.hcount(l, 1n+j)), osc(l, 2n+j),
    Equal.trans(Nat, Nat.add(U32.to_nat(index), U32.to_nat(cc)), Nat.add(osc(l, 1n+j), U32.to_nat(cc)), Nat.add(osc(l, 1n+j), S.hcount(l, 1n+j)), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(cc)), U32.to_nat(index), osc(l, 1n+j), hix), Equal.cong(Nat, Nat, z => Nat.add(osc(l, 1n+j), z), U32.to_nat(cc), S.hcount(l, 1n+j), cc.ok(d0, hd0, l, hl, hn, lenU, j, hlen, h))),
    Equal.sym(Nat, osc(l, 2n+j), Nat.add(osc(l, 1n+j), S.hcount(l, 1n+j)), os.step(l, j)))
  +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(index), U32.to_nat(cc)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(osc(l, 2n+j), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(index), U32.to_nat(cc)), osc(l, 2n+j), es), b32(d0, hd0, osc(l, 2n+j), S.lenl(l), os.le(l, 2n+j), hn))
  Equal.trans(Nat, U32.to_nat((index + cc : U32)), Nat.add(U32.to_nat(index), U32.to_nat(cc)), osc(l, 2n+j), Arr.BP.U.add(index, cc, hb), es)

# The hit test
# ------------

def sub.add(+F: Nat, +r: Nat) -> {Nat.sub(Nat.add(F, r), F) == r : Nat}:
  match F:
    case 0n:
      DM.sub0(r)
    case 1n+(+f):
      sub.add(f, r)

# code2 at least first + count: no hit
def NHU(+c2: U32, +fi: U32, +cc: U32, +R: Nat, +F: Nat, +Cn: Nat, +ec2: {U32.to_nat(c2) == R : Nat}, +efi: {U32.to_nat(fi) == F : Nat}, +ecc: {U32.to_nat(cc) == Cn : Nat}, +hge: {Nat.is_lt(R, Nat.add(F, Cn)) == False{} : Bool}) -> {U32.is_lt((c2 - fi : U32), cc) == False{} : Bool}:
  +hRF = H.le.trans(F, Nat.add(F, Cn), R, Arr.V.Ge.add(F, Cn), hge)
  +hs = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c2), U32.to_nat(fi)), Nat.is_lt(R, F), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(c2), U32.to_nat(fi)), Nat.is_lt(R, U32.to_nat(fi)), Nat.is_lt(R, F), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(fi)), U32.to_nat(c2), R, ec2), Equal.cong(Nat, Bool, z => Nat.is_lt(R, z), U32.to_nat(fi), F, efi)), hRF)
  +es = Equal.trans(Nat, U32.to_nat((c2 - fi : U32)), Nat.sub(U32.to_nat(c2), U32.to_nat(fi)), Nat.sub(R, F), Arr.BP.U.sub(c2, fi, hs),
    Equal.trans(Nat, Nat.sub(U32.to_nat(c2), U32.to_nat(fi)), Nat.sub(R, U32.to_nat(fi)), Nat.sub(R, F), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(fi)), U32.to_nat(c2), R, ec2), Equal.cong(Nat, Nat, z => Nat.sub(R, z), U32.to_nat(fi), F, efi)))
  +ea = DM.add_sub(F, R, hRF)
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(F, Nat.sub(R, F)), Nat.add(F, Cn)), Nat.is_lt(R, Nat.add(F, Cn)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Nat.add(F, Cn)), Nat.add(F, Nat.sub(R, F)), R, ea), hge)
  +h3 = Equal.trans(Bool, Nat.is_lt(Nat.sub(R, F), Cn), Nat.is_lt(Nat.add(F, Nat.sub(R, F)), Nat.add(F, Cn)), False{}, Equal.sym(Bool, Nat.is_lt(Nat.add(F, Nat.sub(R, F)), Nat.add(F, Cn)), Nat.is_lt(Nat.sub(R, F), Cn), Arr.V.Lt.sh(F, Nat.sub(R, F), Cn)), h2)
  Equal.trans(Bool, U32.is_lt((c2 - fi : U32), cc), Nat.is_lt(U32.to_nat((c2 - fi : U32)), U32.to_nat(cc)), False{}, u.lt((c2 - fi : U32), cc),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((c2 - fi : U32)), U32.to_nat(cc)), Nat.is_lt(Nat.sub(R, F), Cn), False{},
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((c2 - fi : U32)), U32.to_nat(cc)), Nat.is_lt(Nat.sub(R, F), U32.to_nat(cc)), Nat.is_lt(Nat.sub(R, F), Cn), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(cc)), U32.to_nat((c2 - fi : U32)), Nat.sub(R, F), es), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.sub(R, F), z), U32.to_nat(cc), Cn, ecc)),
      h3))

# code2 = first + rank, rank below the count: the subtraction is the rank
def HUs(+c2: U32, +fi: U32, +F: Nat, +rk: Nat, +ec2: {U32.to_nat(c2) == Nat.add(F, rk) : Nat}, +efi: {U32.to_nat(fi) == F : Nat}) -> {U32.to_nat((c2 - fi : U32)) == rk : Nat}:
  +hRF = Equal.trans(Bool, Nat.is_lt(U32.to_nat(c2), U32.to_nat(fi)), Nat.is_lt(Nat.add(F, rk), F), False{}, Equal.trans(Bool, Nat.is_lt(U32.to_nat(c2), U32.to_nat(fi)), Nat.is_lt(Nat.add(F, rk), U32.to_nat(fi)), Nat.is_lt(Nat.add(F, rk), F), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(fi)), U32.to_nat(c2), Nat.add(F, rk), ec2), Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(F, rk), z), U32.to_nat(fi), F, efi)), Arr.V.Ge.add(F, rk))
  Equal.trans(Nat, U32.to_nat((c2 - fi : U32)), Nat.sub(U32.to_nat(c2), U32.to_nat(fi)), rk, Arr.BP.U.sub(c2, fi, hRF),
    Equal.trans(Nat, Nat.sub(U32.to_nat(c2), U32.to_nat(fi)), Nat.sub(Nat.add(F, rk), F), rk,
      Equal.trans(Nat, Nat.sub(U32.to_nat(c2), U32.to_nat(fi)), Nat.sub(Nat.add(F, rk), U32.to_nat(fi)), Nat.sub(Nat.add(F, rk), F), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(fi)), U32.to_nat(c2), Nat.add(F, rk), ec2), Equal.cong(Nat, Nat, z => Nat.sub(Nat.add(F, rk), z), U32.to_nat(fi), F, efi)),
      sub.add(F, rk)))

def HU1(+c2: U32, +fi: U32, +cc: U32, +F: Nat, +rk: Nat, +Cn: Nat, +ec2: {U32.to_nat(c2) == Nat.add(F, rk) : Nat}, +efi: {U32.to_nat(fi) == F : Nat}, +ecc: {U32.to_nat(cc) == Cn : Nat}, +hrk: {Nat.is_lt(rk, Cn) == True{} : Bool}) -> {U32.is_lt((c2 - fi : U32), cc) == True{} : Bool}:
  +es = HUs(c2, fi, F, rk, ec2, efi)
  Equal.trans(Bool, U32.is_lt((c2 - fi : U32), cc), Nat.is_lt(U32.to_nat((c2 - fi : U32)), U32.to_nat(cc)), True{}, u.lt((c2 - fi : U32), cc),
    Equal.trans(Bool, Nat.is_lt(U32.to_nat((c2 - fi : U32)), U32.to_nat(cc)), Nat.is_lt(rk, Cn), True{},
      Equal.trans(Bool, Nat.is_lt(U32.to_nat((c2 - fi : U32)), U32.to_nat(cc)), Nat.is_lt(rk, U32.to_nat(cc)), Nat.is_lt(rk, Cn), Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(cc)), U32.to_nat((c2 - fi : U32)), rk, es), Equal.cong(Nat, Bool, z => Nat.is_lt(rk, z), U32.to_nat(cc), Cn, ecc)),
      hrk))

# the symbol's index: index + rank
def HU2(+c2: U32, +fi: U32, +ix: U32, +F: Nat, +rk: Nat, +I: Nat, +ec2: {U32.to_nat(c2) == Nat.add(F, rk) : Nat}, +efi: {U32.to_nat(fi) == F : Nat}, +eix: {U32.to_nat(ix) == I : Nat}, +hb: {Nat.is_lt(Nat.add(I, rk), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}) -> {U32.to_nat((ix + (c2 - fi) : U32)) == Nat.add(I, rk) : Nat}:
  +es = HUs(c2, fi, F, rk, ec2, efi)
  +e2 = Equal.trans(Nat, Nat.add(U32.to_nat(ix), U32.to_nat((c2 - fi : U32))), Nat.add(I, U32.to_nat((c2 - fi : U32))), Nat.add(I, rk), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat((c2 - fi : U32))), U32.to_nat(ix), I, eix), Equal.cong(Nat, Nat, z => Nat.add(I, z), U32.to_nat((c2 - fi : U32)), rk, es))
  +hb2 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(ix), U32.to_nat((c2 - fi : U32))), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(Nat.add(I, rk), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(ix), U32.to_nat((c2 - fi : U32))), Nat.add(I, rk), e2), hb)
  Equal.trans(Nat, U32.to_nat((ix + (c2 - fi) : U32)), Nat.add(U32.to_nat(ix), U32.to_nat((c2 - fi : U32))), Nat.add(I, rk), Arr.BP.U.add(ix, (c2 - fi : U32), hb2), e2)

# The walk, all steps
# -------------------

# the walk's end: a hit, at the symbol's index A, after L bits
def wfin(+w: Wm, +A: Nat, +L: Nat) -> Bool:
  match w:
    case Wm{+len, +code, +first, +index, +at, +hit}:
      Bool.and(hit, Bool.and(Nat.is_eq(U32.to_nat(at), A), Nat.is_eq(U32.to_nat(len), L)))

def wok.hit(g: Nat, +C: Arr.D.BT, +buf: U32, +len: U32, +code: U32, +first: U32, +index: U32, +at: U32) -> {wok(g, C, buf, Wm{len, code, first, index, at, True{}}) == True{} : Bool}:
  match g:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

def wlp.hit(g: Nat, +C: Arr.D.BT, +buf: U32, +len: U32, +code: U32, +first: U32, +index: U32, +at: U32) -> {wlp(g, C, buf, Wm{len, code, first, index, at, True{}}) == Wm{len, code, first, index, at, True{}} : Wm}:
  match g:
    case 0n:
      {==}
    case 1n+(+q):
      {==}

# the end of the walk, on any fields: a hit gives wfin
def WA(+g: Nat, +C: Arr.D.BT, +buf: U32, +len: U32, +code: U32, +first: U32, +index: U32, +at: U32, hit: Bool, +A: Nat, +L: Nat, +eh: {hit == True{} : Bool}, +b16: {Nat.is_lt(U32.to_nat(len), 16n) == True{} : Bool}, +eqA: {Nat.is_eq(U32.to_nat(at), A) == True{} : Bool}, +eqL: {Nat.is_eq(U32.to_nat(len), L) == True{} : Bool}) -> {Bool.and(Bool.and(Nat.is_lt(U32.to_nat(len), 16n), wok(g, C, buf, Wm{len, code, first, index, at, hit})), wfin(wlp(g, C, buf, Wm{len, code, first, index, at, hit}), A, L)) == True{} : Bool}:
  match hit:
    case False{}:
      Arr.C1.Bool.clash.ft({Bool.and(Bool.and(Nat.is_lt(U32.to_nat(len), 16n), wok(g, C, buf, Wm{len, code, first, index, at, False{}})), wfin(wlp(g, C, buf, Wm{len, code, first, index, at, False{}}), A, L)) == True{} : Bool}, eh)
    case True{}:
      +e1 = wok.hit(g, C, buf, len, code, first, index, at)
      +e2 = wlp.hit(g, C, buf, len, code, first, index, at)
      %Equal.sym(Bool, wok(g, C, buf, Wm{len, code, first, index, at, True{}}), True{}, e1) : {Bool.and(Bool.and(Nat.is_lt(U32.to_nat(len), 16n), _), wfin(wlp(g, C, buf, Wm{len, code, first, index, at, True{}}), A, L)) == True{} : Bool}
      %Equal.sym(Wm, wlp(g, C, buf, Wm{len, code, first, index, at, True{}}), Wm{len, code, first, index, at, True{}}, e2) : {Bool.and(Bool.and(Nat.is_lt(U32.to_nat(len), 16n), True{}), wfin(_, A, L)) == True{} : Bool}
      Arr.BP.and.mk(Bool.and(Nat.is_lt(U32.to_nat(len), 16n), True{}), wfin(Wm{len, code, first, index, at, True{}}, A, L), Arr.BP.and.mk(Nat.is_lt(U32.to_nat(len), 16n), True{}, b16, {==}),
        Arr.BP.and.mk(True{}, Bool.and(Nat.is_eq(U32.to_nat(at), A), Nat.is_eq(U32.to_nat(len), L)), {==}, Arr.BP.and.mk(Nat.is_eq(U32.to_nat(at), A), Nat.is_eq(U32.to_nat(len), L), eqA, eqL)))

# osc + rank below 2^32
def tb0(+d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +j: Nat, +rk: Nat, +hr: {Nat.is_lt(rk, S.hcount(l, 1n+j)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(osc(l, 1n+j), rk), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  H.lt.le.trans(Nat.add(osc(l, 1n+j), rk), Nat.add(osc(l, 1n+j), S.hcount(l, 1n+j)), Arr.C4.Nat.up(32n, 1n),
    Equal.trans(Bool, Nat.is_lt(Nat.add(osc(l, 1n+j), rk), Nat.add(osc(l, 1n+j), S.hcount(l, 1n+j))), Nat.is_lt(rk, S.hcount(l, 1n+j)), True{}, Arr.V.Lt.sh(osc(l, 1n+j), rk, S.hcount(l, 1n+j)), hr),
    Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(32n, 1n), Nat.add(osc(l, 1n+j), S.hcount(l, 1n+j))), Nat.is_lt(Arr.C4.Nat.up(32n, 1n), osc(l, 2n+j)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.C4.Nat.up(32n, 1n), z), Nat.add(osc(l, 1n+j), S.hcount(l, 1n+j)), osc(l, 2n+j), Equal.sym(Nat, osc(l, 2n+j), Nat.add(osc(l, 1n+j), S.hcount(l, 1n+j)), os.step(l, j))), Arr.V.Lt.asym(osc(l, 2n+j), Arr.C4.Nat.up(32n, 1n), b32(d0, hd0, osc(l, 2n+j), S.lenl(l), os.le(l, 2n+j), hn))))

# the last step: the code is complete at length 1 + j
def WV0(+g: Nat, +d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +j: Nat, +hL: {S.nth(l, s) == 1n+j : Nat}, +h15: {Nat.is_lt(j, 15n) == True{} : Bool}, +buf: U32, +hc: {rv(1n+j, U32.to_nat(buf)) == S.hcode(l, s) : Nat}, +lenU: U32, +hlen: {U32.to_nat(lenU) == j : Nat}, +cp: U32, +hcp: {U32.to_nat(cp) == rv(j, U32.to_nat(buf)) : Nat}, +first: U32, +hfi: {U32.to_nat(first) == S.hfirst(l, 1n+j) : Nat}, +index: U32, +hix: {U32.to_nat(index) == osc(l, 1n+j) : Nat}, +at: U32) -> {Bool.and(wok(1n+g, K.Cz(l), buf, Wm{lenU, U32.shln(cp, 1n), first, index, at, False{}}), wfin(wlp(1n+g, K.Cz(l), buf, Wm{lenU, U32.shln(cp, 1n), first, index, at, False{}}), Nat.add(osc(l, 1n+j), S.hcnt(l, s, 1n+j)), 1n+j)) == True{} : Bool}:
  +hl = H.hv.le15(l, P, hv)
  +F = S.hfirst(l, 1n+j)
  +rk = S.hcnt(l, s, 1n+j)
  +ehc = Equal.cong(Nat, Nat, z => Nat.add(S.hfirst(l, z), S.hcnt(l, s, z)), S.nth(l, s), 1n+j, hL)
  +ec2 = Equal.trans(Nat, U32.to_nat(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1))), rv(1n+j, U32.to_nat(buf)), Nat.add(F, rk), cg.ok(cp, buf, lenU, j, hlen, hcp, Arr.BP.lt.trans(j, 15n, 31n, h15, {==})), Equal.trans(Nat, rv(1n+j, U32.to_nat(buf)), S.hcode(l, s), Nat.add(F, rk), hc, ehc))
  +ecc = cc.ok(d0, hd0, l, hl, hn, lenU, j, hlen, h15)
  +eh = HU1(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)), first, Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))), F, rk, S.hcount(l, 1n+j), ec2, hfi, ecc, H.rank.lt(l, s, j, hs, hL))
  +hb0 = tb0(d0, hd0, l, hn, j, rk, H.rank.lt(l, s, j, hs, hL))
  +ea = HU2(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)), first, index, F, rk, osc(l, 1n+j), ec2, hfi, hix, hb0)
  +eqA = Equal.trans(Bool, Nat.is_eq(U32.to_nat((index + (U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first) : U32)), Nat.add(osc(l, 1n+j), S.hcnt(l, s, 1n+j))), Nat.is_eq(Nat.add(osc(l, 1n+j), S.hcnt(l, s, 1n+j)), Nat.add(osc(l, 1n+j), S.hcnt(l, s, 1n+j))), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, Nat.add(osc(l, 1n+j), S.hcnt(l, s, 1n+j))), U32.to_nat((index + (U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first) : U32)), Nat.add(osc(l, 1n+j), S.hcnt(l, s, 1n+j)), ea), H.eqr(Nat.add(osc(l, 1n+j), S.hcnt(l, s, 1n+j))))
  +el = len1(lenU, j, hlen, h15)
  +eqL = Equal.trans(Bool, Nat.is_eq(U32.to_nat((lenU + 1 : U32)), 1n+j), Nat.is_eq(1n+j, 1n+j), True{}, Equal.cong(Nat, Bool, z => Nat.is_eq(z, 1n+j), U32.to_nat((lenU + 1 : U32)), 1n+j, el), H.eqr(1n+j))
  +b16 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((lenU + 1 : U32)), 16n), Nat.is_lt(1n+j, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat((lenU + 1 : U32)), 1n+j, el), h15)
  WA(g, K.Cz(l), buf, (lenU + 1 : U32), U32.shln(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)), 1n), U32.shln((first + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32), 1n), (index + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32), (index + (U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first) : U32), U32.is_lt((U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first : U32), Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))), Nat.add(osc(l, 1n+j), S.hcnt(l, s, 1n+j)), 1n+j, eh, b16, eqA, eqL)

# a step without a hit, on any fields
def WS(+f: Nat, +C: Arr.D.BT, +buf: U32, +len: U32, +code: U32, +first: U32, +index: U32, +at: U32, hit: Bool, +A: Nat, +L: Nat, +eh: {hit == False{} : Bool}, +b16: {Nat.is_lt(U32.to_nat(len), 16n) == True{} : Bool}, +ih: {Bool.and(wok(f, C, buf, Wm{len, code, first, index, at, False{}}), wfin(wlp(f, C, buf, Wm{len, code, first, index, at, False{}}), A, L)) == True{} : Bool}) -> {Bool.and(Bool.and(Nat.is_lt(U32.to_nat(len), 16n), wok(f, C, buf, Wm{len, code, first, index, at, hit})), wfin(wlp(f, C, buf, Wm{len, code, first, index, at, hit}), A, L)) == True{} : Bool}:
  match hit:
    case True{}:
      Arr.C1.Bool.clash.tf({Bool.and(Bool.and(Nat.is_lt(U32.to_nat(len), 16n), wok(f, C, buf, Wm{len, code, first, index, at, True{}})), wfin(wlp(f, C, buf, Wm{len, code, first, index, at, True{}}), A, L)) == True{} : Bool}, eh)
    case False{}:
      +W : Wm = Wm{len, code, first, index, at, False{}}
      +a1 = Arr.BP.and.l(wok(f, C, buf, W), wfin(wlp(f, C, buf, W), A, L), ih)
      +a2 = Arr.BP.and.r(wok(f, C, buf, W), wfin(wlp(f, C, buf, W), A, L), ih)
      Arr.BP.and.mk(Bool.and(Nat.is_lt(U32.to_nat(len), 16n), wok(f, C, buf, W)), wfin(wlp(f, C, buf, W), A, L), Arr.BP.and.mk(Nat.is_lt(U32.to_nat(len), 16n), wok(f, C, buf, W), b16, a1), a2)

def lt.ss(+a: Nat, +b: Nat, +h: {Nat.is_lt(1n+a, b) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  Arr.V.Lt.mono(a, 1n, b, Equal.trans(Bool, Nat.is_lt(Nat.add(a, 1n), b), Nat.is_lt(1n+a, b), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, b), Nat.add(a, 1n), 1n+a, Arr.BP.add.one(a)), h))

# the walk from step j: L = 1 + K + j bits in, the code hits, at its index
def WV(K: Nat, +g: Nat, +d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +j: Nat, +L: Nat, +hLe: {L == 1n+Nat.add(K, j) : Nat}, +hL: {S.nth(l, s) == L : Nat}, +h16: {Nat.is_lt(L, 16n) == True{} : Bool}, +buf: U32, +hc: {rv(L, U32.to_nat(buf)) == S.hcode(l, s) : Nat}, +lenU: U32, +hlen: {U32.to_nat(lenU) == j : Nat}, +cp: U32, +hcp: {U32.to_nat(cp) == rv(j, U32.to_nat(buf)) : Nat}, +first: U32, +hfi: {U32.to_nat(first) == S.hfirst(l, 1n+j) : Nat}, +index: U32, +hix: {U32.to_nat(index) == osc(l, 1n+j) : Nat}, +at: U32) -> {Bool.and(wok(1n+Nat.add(K, g), K.Cz(l), buf, Wm{lenU, U32.shln(cp, 1n), first, index, at, False{}}), wfin(wlp(1n+Nat.add(K, g), K.Cz(l), buf, Wm{lenU, U32.shln(cp, 1n), first, index, at, False{}}), Nat.add(osc(l, L), S.hcnt(l, s, L)), L)) == True{} : Bool}:
  match K:
    case 0n:
      +eL = Equal.sym(Nat, L, 1n+j, hLe)
      +hL0 = Equal.trans(Nat, S.nth(l, s), L, 1n+j, hL, hLe)
      +hc0 = Equal.trans(Nat, rv(1n+j, U32.to_nat(buf)), rv(L, U32.to_nat(buf)), S.hcode(l, s), Equal.cong(Nat, Nat, z => rv(z, U32.to_nat(buf)), 1n+j, L, eL), hc)
      +h15 = Equal.trans(Bool, Nat.is_lt(j, 15n), Nat.is_lt(L, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 1n+j, L, eL), h16)
      %Equal.sym(Nat, L, 1n+j, hLe) : {Bool.and(wok(1n+g, K.Cz(l), buf, Wm{lenU, U32.shln(cp, 1n), first, index, at, False{}}), wfin(wlp(1n+g, K.Cz(l), buf, Wm{lenU, U32.shln(cp, 1n), first, index, at, False{}}), Nat.add(osc(l, _), S.hcnt(l, s, _)), _)) == True{} : Bool}
      WV0(g, d0, hd0, l, P, hP, hv, hn, s, hs, j, hL0, h15, buf, hc0, lenU, hlen, cp, hcp, first, hfi, index, hix, at)
    case 1n+(+k):
      +hl = H.hv.le15(l, P, hv)
      +e2 = Equal.trans(Nat, L, 2n+Nat.add(k, j), 1n+Nat.add(k, 1n+j), hLe, Equal.cong(Nat, Nat, z => 1n+z, 1n+Nat.add(k, j), Nat.add(k, 1n+j), Equal.sym(Nat, Nat.add(k, 1n+j), 1n+Nat.add(k, j), Arr.C4.Nat.add_succ(k, j))))
      +hlt = Equal.trans(Bool, Nat.is_lt(2n+Nat.add(k, j), 16n), Nat.is_lt(L, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), 2n+Nat.add(k, j), L, Equal.sym(Nat, L, 2n+Nat.add(k, j), hLe)), h16)
      +hkj = B.lt.add.r(k, j, 14n, hlt)
      +hj15 = Arr.BP.lt.trans(j, 14n, 15n, hkj, {==})
      +hc1 = Equal.trans(Nat, rv(1n+Nat.add(k, 1n+j), U32.to_nat(buf)), rv(L, U32.to_nat(buf)), S.hcode(l, s), Equal.cong(Nat, Nat, z => rv(z, U32.to_nat(buf)), 1n+Nat.add(k, 1n+j), L, Equal.sym(Nat, L, 1n+Nat.add(k, 1n+j), e2)), hc)
      +hL1 = Equal.trans(Nat, S.nth(l, s), L, 1n+Nat.add(k, 1n+j), hL, e2)
      +nh = NOHIT(l, s, k, 1n+j, U32.to_nat(buf), hL1, hc1)
      +hge = Equal.trans(Bool, Nat.is_lt(rv(1n+j, U32.to_nat(buf)), Nat.add(S.hfirst(l, 1n+j), S.hcount(l, 1n+j))), Nat.is_lt(rv(1n+j, U32.to_nat(buf)), H.Wd(l, 1n+j)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(rv(1n+j, U32.to_nat(buf)), z), Nat.add(S.hfirst(l, 1n+j), S.hcount(l, 1n+j)), H.Wd(l, 1n+j), H.W.eq(l, 1n+j)), nh)
      +ec2 = cg.ok(cp, buf, lenU, j, hlen, hcp, Arr.BP.lt.trans(j, 15n, 31n, hj15, {==}))
      +ecc = cc.ok(d0, hd0, l, hl, hn, lenU, j, hlen, hj15)
      +eh = NHU(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)), first, Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))), rv(1n+j, U32.to_nat(buf)), S.hfirst(l, 1n+j), S.hcount(l, 1n+j), ec2, hfi, ecc, hge)
      +el = len1(lenU, j, hlen, hj15)
      +b16 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((lenU + 1 : U32)), 16n), Nat.is_lt(1n+j, 16n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 16n), U32.to_nat((lenU + 1 : U32)), 1n+j, el), hj15)
      +ef = fi.ok(d0, hd0, l, P, hP, hv, hn, lenU, j, hlen, hkj, first, hfi)
      +ei = ix.ok(d0, hd0, l, hl, hn, lenU, j, hlen, hj15, index, hix)
      +ih = WV(k, g, d0, hd0, l, P, hP, hv, hn, s, hs, 1n+j, L, e2, hL, h16, buf, hc, (lenU + 1 : U32), el, U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)), ec2, U32.shln((first + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32), 1n), ef, (index + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32), ei, (index + (U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first) : U32))
      WS(1n+Nat.add(k, g), K.Cz(l), buf, (lenU + 1 : U32), U32.shln(U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)), 1n), U32.shln((first + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32), 1n), (index + Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32))) : U32), (index + (U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first) : U32), U32.is_lt((U32.or(U32.shln(cp, 1n), U32.and(U32.shrn(buf, U32.to_nat(lenU)), 1)) - first : U32), Arr.AR.A.at(4n, K.Cz(l), U32.to_nat((lenU + 1 : U32)))), Nat.add(osc(l, L), S.hcnt(l, s, L)), L, eh, b16, ih)

# The walk from the start
# -----------------------

# a live symbol s of length L = 1 + K, whose code the buffer's first L bits
# read: the walk, with fuel 1 + K + g, reads only the counts, hits, at index
# osc(L) + rank, after L bits
def WALK(+K: Nat, +g: Nat, +d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hL: {S.nth(l, s) == 1n+K : Nat}, +h16: {Nat.is_lt(1n+K, 16n) == True{} : Bool}, +buf: U32, +hc: {rv(1n+K, U32.to_nat(buf)) == S.hcode(l, s) : Nat}) -> {Bool.and(wok(1n+Nat.add(K, g), K.Cz(l), buf, Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}}), wfin(wlp(1n+Nat.add(K, g), K.Cz(l), buf, Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}}), Nat.add(osc(l, 1n+K), S.hcnt(l, s, 1n+K)), 1n+K)) == True{} : Bool}:
  +hLe = Equal.cong(Nat, Nat, z => 1n+z, K, Nat.add(K, 0n), Equal.sym(Nat, Nat.add(K, 0n), K, Arr.C4.Nat.add_zero(K)))
  WV(K, g, d0, hd0, l, P, hP, hv, hn, s, hs, 0n, 1n+K, hLe, hL, h16, buf, hc, 0, {==}, 0, {==}, 0, {==}, 0, Equal.sym(Nat, osc(l, 1n), 0n, os.one(l)), 0)

# hl_loop itself, from inflate's start state, is that mirror
def WALK.eq(+K: Nat, +g: Nat, +d0: Nat, +hd0: {Nat.is_lt(d0, 32n) == True{} : Bool}, +l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +hn: {Nat.is_lt(S.lenl(l), Arr.AR.P2(d0)) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hL: {S.nth(l, s) == 1n+K : Nat}, +h16: {Nat.is_lt(1n+K, 16n) == True{} : Bool}, +buf: U32, +hc: {rv(1n+K, U32.to_nat(buf)) == S.hcode(l, s) : Nat}) -> {D.hl_loop(1n+Nat.add(K, g), D.Hl{Arr.AR.toArr(K.Cz(l)), buf, 0, 0, 0, 0, 0, False{}}) == realw(K.Cz(l), buf, wlp(1n+Nat.add(K, g), K.Cz(l), buf, Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}})) : D.Hl}:
  +ok = WALK(K, g, d0, hd0, l, P, hP, hv, hn, s, hs, hL, h16, buf, hc)
  WL(1n+Nat.add(K, g), K.Cz(l), K.Cz.perf(l), buf, Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}}, Arr.BP.and.l(wok(1n+Nat.add(K, g), K.Cz(l), buf, Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}}), wfin(wlp(1n+Nat.add(K, g), K.Cz(l), buf, Wm{0, U32.shln(0, 1n), 0, 0, 0, False{}}), Nat.add(osc(l, 1n+K), S.hcnt(l, s, 1n+K)), 1n+K), ok))

# the buffer's low 15 bits start with s's code: its first L bits read it
def WALK.bits(+l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +K: Nat, +k: Nat, +hL: {S.nth(l, s) == 1n+K : Nat}, +hK: {Nat.is_lt(K, 15n) == True{} : Bool}, +h15: {Nat.add(1n+K, k) == 15n : Nat}, +buf: U32, +rest: List<&2, Bool>, +hb: {S.bitsn(15n, buf) == S.app(S.hbits(l, s), rest) : List<&2, Bool>}) -> {rv(1n+K, U32.to_nat(buf)) == S.hcode(l, s) : Nat}:
  +X = U32.to_nat(buf)
  +c = S.hcode(l, s)
  +e1 = Equal.trans(List<&2, Bool>, B.lsb(Nat.add(1n+K, k), X), B.lsb(15n, X), S.app(S.msb(1n+K, c), rest),
    Equal.cong(Nat, List<&2, Bool>, z => B.lsb(z, X), Nat.add(1n+K, k), 15n, h15),
    Equal.trans(List<&2, Bool>, B.lsb(15n, X), S.bitsn(15n, buf), S.app(S.msb(1n+K, c), rest), Equal.sym(List<&2, Bool>, S.bitsn(15n, buf), B.lsb(15n, X), B.bitsn.lsb(15n, buf)),
      Equal.trans(List<&2, Bool>, S.bitsn(15n, buf), S.app(S.hbits(l, s), rest), S.app(S.msb(1n+K, c), rest), hb,
        Equal.cong(Nat, List<&2, Bool>, z => S.app(S.msb(z, c), rest), S.nth(l, s), 1n+K, hL))))
  RVL(1n+K, k, X, c, rest, H.code.lt(l, P, hP, hv, s, K, hs, hL, hK), e1)
