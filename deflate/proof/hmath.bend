# Huffman layer, the arithmetic of canonical codes (pure Nat, over
# spec.bend's definitions). Wd(l, L) = hfirst(l, L) + hcount(l, L): the
# codes of length L run from hfirst to Wd, and Kraft's inequality is
# Wd(l, L) <= 2^L for every L <= 15.
import Base
import ./spec.bend as S
import ../../proof-kit/array.bend as Arr

def Wd(+l: List<&2, Nat>, +L: Nat) -> Nat:
  match L:
    case 0n:
      0n
    case 1n+(+m):
      Nat.add(Nat.double(Wd(l, m)), S.hcount(l, 1n+m))

def W.eq(+l: List<&2, Nat>, +m: Nat) -> {Nat.add(S.hfirst(l, m), S.hcount(l, m)) == Wd(l, m) : Nat}:
  match m:
    case 0n:
      {==}
    case 1n+(+k):
      Equal.cong(Nat, Nat, z => Nat.add(Nat.double(z), S.hcount(l, 1n+k)), Nat.add(S.hfirst(l, k), S.hcount(l, k)), Wd(l, k), W.eq(l, k))

# the first code of length 1 + m is twice Wd(m)
def F.eq(+l: List<&2, Nat>, +m: Nat) -> {S.hfirst(l, 1n+m) == Nat.double(Wd(l, m)) : Nat}:
  Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(S.hfirst(l, m), S.hcount(l, m)), Wd(l, m), W.eq(l, m))

def lt.self0(n: Nat) -> {Nat.is_lt(n, 1n+n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+m:
      lt.self0(m)

def eqr(+n: Nat) -> {Nat.is_eq(n, n) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      eqr(m)

def lt.irr(+n: Nat) -> {Nat.is_lt(n, n) == False{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      lt.irr(m)

# a <= b <= c
def le.trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(b, a) == False{} : Bool}, +h2: {Nat.is_lt(c, b) == False{} : Bool}) -> {Nat.is_lt(c, a) == False{} : Bool}:
  match a b c:
    case 0n b c:
      Arr.V.Lt.no0(c)
    case 1n+(+x) 0n c:
      Arr.C1.Bool.clash.tf({Nat.is_lt(c, 1n+x) == False{} : Bool}, h1)
    case 1n+(+x) 1n+(+y) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(0n, 1n+x) == False{} : Bool}, h2)
    case 1n+(+x) 1n+(+y) 1n+(+z):
      le.trans(x, y, z, h1, h2)

def dbl.le(+a: Nat, +b: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(Nat.double(b), Nat.double(a)) == False{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.double(b), Nat.double(a)), Nat.is_lt(b, a), False{}, Arr.BP.dbl.lt(b, a), h)

# a < b <= c
def lt.le.trans(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(c, b) == False{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  match a b c:
    case a 0n c:
      Arr.C1.Bool.clash.ft({Nat.is_lt(a, c) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(a, 0n), True{}, Equal.sym(Bool, Nat.is_lt(a, 0n), False{}, Arr.V.Lt.no0(a)), h1))
    case a 1n+(+y) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(a, 0n) == True{} : Bool}, h2)
    case 0n 1n+(+y) 1n+(+z):
      {==}
    case 1n+(+x) 1n+(+y) 1n+(+z):
      lt.le.trans(x, y, z, h1, h2)

# Wd(k + L) >= 2^k Wd(L)
def W.grow(+l: List<&2, Nat>, +k: Nat, +L: Nat) -> {Nat.is_lt(Wd(l, Nat.add(k, L)), Arr.C4.Nat.up(k, Wd(l, L))) == False{} : Bool}:
  match k:
    case 0n:
      lt.irr(Wd(l, L))
    case 1n+(+q):
      +X = Wd(l, Nat.add(q, L))
      +C = S.hcount(l, 1n+Nat.add(q, L))
      le.trans(Arr.C4.Nat.up(1n+q, Wd(l, L)), Nat.double(X), Nat.add(Nat.double(X), C),
        dbl.le(Arr.C4.Nat.up(q, Wd(l, L)), X, W.grow(l, q, L)), Arr.V.Ge.add(Nat.double(X), C))

def up.p2(+k: Nat, +L: Nat) -> {Arr.C4.Nat.up(k, S.p2(L)) == S.p2(Nat.add(k, L)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(q, S.p2(L)), S.p2(Nat.add(q, L)), up.p2(q, L))

def up.lt(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(k, a), Arr.C4.Nat.up(k, b)) == True{} : Bool}:
  match k:
    case 0n:
      h
    case 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(Nat.double(Arr.C4.Nat.up(q, a)), Nat.double(Arr.C4.Nat.up(q, b))), Nat.is_lt(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b)), True{}, Arr.BP.dbl.lt(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b)), up.lt(q, a, b, h))

def not.t(+b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)

def le.flip(+x: Nat, +y: Nat, +h: {Nat.is_le(x, y) == True{} : Bool}) -> {Nat.is_lt(y, x) == False{} : Bool}:
  not.t(Nat.is_lt(y, x), Equal.trans(Bool, Bool.not(Nat.is_lt(y, x)), Nat.is_le(x, y), True{}, Equal.sym(Bool, Nat.is_le(x, y), Bool.not(Nat.is_lt(y, x)), Arr.V.Le.lt(x, y)), h))

# one symbol of length h, weighted at level L: 2^(L - h) when 1 <= h <= L
def ind(+h: Nat, +L: Nat) -> Nat:
  match L:
    case 0n:
      0n
    case 1n+(+m):
      Nat.add(Nat.double(ind(h, m)), Bool.pick(Nat, Nat.is_eq(h, 1n+m), 1n, 0n))

def W.cons(+h: Nat, +t: List<&2, Nat>, +L: Nat) -> {Wd(Con{h, t}, L) == Nat.add(ind(h, L), Wd(t, L)) : Nat}:
  match L:
    case 0n:
      {==}
    case 1n+(+m):
      +I = Bool.pick(Nat, Nat.is_eq(h, 1n+m), 1n, 0n)
      +C = S.hcount(t, 1n+m)
      +a = ind(h, m)
      +b = Wd(t, m)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(Nat.double(z), Nat.add(I, C)), Wd(Con{h, t}, m), Nat.add(a, b), W.cons(h, t, m))
      +e2 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.add(I, C)), Nat.double(Nat.add(a, b)), Nat.add(Nat.double(a), Nat.double(b)), Arr.C4.Nat.double_add(a, b))
      +e3 = Arr.C4.Nat.add_swap(Nat.double(a), Nat.double(b), I, C)
      Equal.trans(Nat, Nat.add(Nat.double(Wd(Con{h, t}, m)), Nat.add(I, C)), Nat.add(Nat.double(Nat.add(a, b)), Nat.add(I, C)), Nat.add(Nat.add(Nat.double(a), I), Nat.add(Nat.double(b), C)), e1,
        Equal.trans(Nat, Nat.add(Nat.double(Nat.add(a, b)), Nat.add(I, C)), Nat.add(Nat.add(Nat.double(a), Nat.double(b)), Nat.add(I, C)), Nat.add(Nat.add(Nat.double(a), I), Nat.add(Nat.double(b), C)), e2, e3))

def ind.zero(+L: Nat) -> {ind(0n, L) == 0n : Nat}:
  match L:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(Nat, Nat, z => Nat.add(Nat.double(z), 0n), ind(0n, m), 0n, ind.zero(m))

def ne.lt(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_eq(a, b) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, h)
    case 0n 1n+(+y):
      {==}
    case 1n+(+x) 0n:
      {==}
    case 1n+(+x) 1n+(+y):
      ne.lt(x, y, h)

def eq.lt.no(+h: Nat, +L: Nat, +hl: {Nat.is_lt(L, h) == True{} : Bool}) -> {Nat.is_eq(h, L) == False{} : Bool}:
  match h L:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_eq(0n, 0n) == False{} : Bool}, hl)
    case 0n 1n+(+m):
      {==}
    case 1n+(+g) 0n:
      {==}
    case 1n+(+g) 1n+(+m):
      eq.lt.no(g, m, hl)

def ind.low(+h: Nat, +L: Nat, +hl: {Nat.is_lt(L, h) == True{} : Bool}) -> {ind(h, L) == 0n : Nat}:
  match L:
    case 0n:
      {==}
    case 1n+(+m):
      +hm = Arr.BP.lt.trans(m, 1n+m, h, lt.self0(m), hl)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(Nat.double(z), Bool.pick(Nat, Nat.is_eq(h, 1n+m), 1n, 0n)), ind(h, m), 0n, ind.low(h, m, hm))
      +e2 = Equal.cong(Bool, Nat, c => Nat.add(0n, Bool.pick(Nat, c, 1n, 0n)), Nat.is_eq(h, 1n+m), False{}, eq.lt.no(h, 1n+m, hl))
      Equal.trans(Nat, ind(h, 1n+m), Nat.add(0n, Bool.pick(Nat, Nat.is_eq(h, 1n+m), 1n, 0n)), 0n, e1, e2)

def lt.addk(+j: Nat, +k: Nat) -> {Nat.is_lt(j, Nat.add(k, 1n+j)) == True{} : Bool}:
  match k:
    case 0n:
      lt.self0(j)
    case 1n+(+q):
      Arr.V.Lt.succ(j, Nat.add(q, 1n+j), lt.addk(j, q))

def ind.at(+j: Nat, +k: Nat) -> {ind(1n+j, Nat.add(k, 1n+j)) == S.p2(k) : Nat}:
  match k:
    case 0n:
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(Nat.double(z), Bool.pick(Nat, Nat.is_eq(j, j), 1n, 0n)), ind(1n+j, j), 0n, ind.low(1n+j, j, lt.self0(j)))
      +e2 = Equal.cong(Bool, Nat, c => Nat.add(0n, Bool.pick(Nat, c, 1n, 0n)), Nat.is_eq(j, j), True{}, eqr(j))
      Equal.trans(Nat, ind(1n+j, 1n+j), Nat.add(0n, Bool.pick(Nat, Nat.is_eq(j, j), 1n, 0n)), 1n, e1, e2)
    case 1n+(+q):
      +X = Nat.add(q, 1n+j)
      +e1 = Equal.cong(Nat, Nat, z => Nat.add(Nat.double(z), Bool.pick(Nat, Nat.is_eq(j, X), 1n, 0n)), ind(1n+j, X), S.p2(q), ind.at(j, q))
      +e2 = Equal.cong(Bool, Nat, c => Nat.add(Nat.double(S.p2(q)), Bool.pick(Nat, c, 1n, 0n)), Nat.is_eq(j, X), False{}, ne.lt(j, X, lt.addk(j, q)))
      Equal.trans(Nat, ind(1n+j, 1n+X), Nat.add(Nat.double(S.p2(q)), Bool.pick(Nat, Nat.is_eq(j, X), 1n, 0n)), Nat.double(S.p2(q)), e1,
        Equal.trans(Nat, Nat.add(Nat.double(S.p2(q)), Bool.pick(Nat, Nat.is_eq(j, X), 1n, 0n)), Nat.add(Nat.double(S.p2(q)), 0n), Nat.double(S.p2(q)), e2, Arr.C4.Nat.add_zero(Nat.double(S.p2(q)))))

def W.nil(+L: Nat) -> {Wd([], L) == 0n : Nat}:
  match L:
    case 0n:
      {==}
    case 1n+(+m):
      Equal.cong(Nat, Nat, z => Nat.add(Nat.double(z), 0n), Wd([], m), 0n, W.nil(m))

def kpart(+h: Nat) -> Nat:
  match h:
    case 0n:
      0n
    case 1n+(+m):
      S.p2(Nat.sub(15n, 1n+m))

def kraft.cons(+h: Nat, +t: List<&2, Nat>) -> {S.kraft_go(Con{h, t}) == Nat.add(kpart(h), S.kraft_go(t)) : Nat}:
  match h:
    case 0n:
      {==}
    case 1n+(+m):
      {==}

def K.ind(+h: Nat, +hle: {Nat.is_le(h, 15n) == True{} : Bool}) -> {ind(h, 15n) == kpart(h) : Nat}:
  match h:
    case 0n:
      ind.zero(15n)
    case 1n+(+m):
      +k = Nat.sub(15n, 1n+m)
      +e15 = Arr.V.Sub.back(15n, 1n+m, le.flip(1n+m, 15n, hle))
      +ek = Equal.trans(Nat, Nat.add(k, 1n+m), Nat.add(1n+m, k), 15n, Arr.C4.Nat.add_comm(k, 1n+m), e15)
      Equal.trans(Nat, ind(1n+m, 15n), ind(1n+m, Nat.add(k, 1n+m)), S.p2(k), Equal.cong(Nat, Nat, z => ind(1n+m, z), 15n, Nat.add(k, 1n+m), Equal.sym(Nat, Nat.add(k, 1n+m), 15n, ek)), ind.at(m, k))

# Kraft's sum, per symbol, is Wd at 15
def K.sum(+l: List<&2, Nat>, +h: {S.all_le15(l) == True{} : Bool}) -> {Wd(l, 15n) == S.kraft_go(l) : Nat}:
  match l:
    case Nil{}:
      W.nil(15n)
    case Con{+x, +t}:
      +hx = Arr.BP.and.l(Nat.is_le(x, 15n), S.all_le15(t), h)
      +ht = Arr.BP.and.r(Nat.is_le(x, 15n), S.all_le15(t), h)
      +e1 = W.cons(x, t, 15n)
      +e2 = Equal.cong(Nat, Nat, z => Nat.add(z, Wd(t, 15n)), ind(x, 15n), kpart(x), K.ind(x, hx))
      +e3 = Equal.cong(Nat, Nat, z => Nat.add(kpart(x), z), Wd(t, 15n), S.kraft_go(t), K.sum(t, ht))
      Equal.trans(Nat, Wd(Con{x, t}, 15n), Nat.add(ind(x, 15n), Wd(t, 15n)), S.kraft_go(Con{x, t}), e1,
        Equal.trans(Nat, Nat.add(ind(x, 15n), Wd(t, 15n)), Nat.add(kpart(x), Wd(t, 15n)), S.kraft_go(Con{x, t}), e2,
          Equal.trans(Nat, Nat.add(kpart(x), Wd(t, 15n)), Nat.add(kpart(x), S.kraft_go(t)), S.kraft_go(Con{x, t}), e3, Equal.sym(Nat, S.kraft_go(Con{x, t}), Nat.add(kpart(x), S.kraft_go(t)), kraft.cons(x, t)))))

def hv.le15(+l: List<&2, Nat>, +P: Nat, +hv: {S.hvalid(l, P) == True{} : Bool}) -> {S.all_le15(l) == True{} : Bool}:
  Arr.BP.and.l(S.all_le15(l), Nat.is_le(S.kraft_go(l), P), hv)

# Wd(15) <= P
def W15.le(+l: List<&2, Nat>, +P: Nat, +hv: {S.hvalid(l, P) == True{} : Bool}) -> {Nat.is_lt(P, Wd(l, 15n)) == False{} : Bool}:
  +hk = le.flip(S.kraft_go(l), P, Arr.BP.and.r(S.all_le15(l), Nat.is_le(S.kraft_go(l), P), hv))
  Equal.trans(Bool, Nat.is_lt(P, Wd(l, 15n)), Nat.is_lt(P, S.kraft_go(l)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P, z), Wd(l, 15n), S.kraft_go(l), K.sum(l, hv.le15(l, P, hv))), hk)

# the case split of the bound, k + M = 15
def KB(+l: List<&2, Nat>, +P: Nat, +k: Nat, +M: Nat, +hQ: {S.p2(Nat.add(k, M)) == P : Nat}, +hW: {Nat.is_lt(P, Wd(l, Nat.add(k, M))) == False{} : Bool}, +b: Bool, +eb: {Nat.is_lt(S.p2(M), Wd(l, M)) == b : Bool}) -> {Nat.is_lt(S.p2(M), Wd(l, M)) == False{} : Bool}:
  match b:
    case False{}:
      eb
    case True{}:
      +u = up.lt(k, S.p2(M), Wd(l, M), eb)
      +u2 = Equal.trans(Bool, Nat.is_lt(P, Arr.C4.Nat.up(k, Wd(l, M))), Nat.is_lt(Arr.C4.Nat.up(k, S.p2(M)), Arr.C4.Nat.up(k, Wd(l, M))), True{},
        Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(k, Wd(l, M))), P, Arr.C4.Nat.up(k, S.p2(M)), Equal.trans(Nat, P, S.p2(Nat.add(k, M)), Arr.C4.Nat.up(k, S.p2(M)), Equal.sym(Nat, S.p2(Nat.add(k, M)), P, hQ), Equal.sym(Nat, Arr.C4.Nat.up(k, S.p2(M)), S.p2(Nat.add(k, M)), up.p2(k, M)))), u)
      +c = lt.le.trans(P, Arr.C4.Nat.up(k, Wd(l, M)), Wd(l, Nat.add(k, M)), u2, W.grow(l, k, M))
      Arr.C1.Bool.clash.tf({Nat.is_lt(S.p2(M), Wd(l, M)) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(P, Wd(l, Nat.add(k, M))), False{}, Equal.sym(Bool, Nat.is_lt(P, Wd(l, Nat.add(k, M))), True{}, c), hW))

# Kraft: every Wd(l, M) <= 2^M, M <= 15, for P = 2^15
def kraft(+l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +M: Nat, +hM: {Nat.is_lt(M, 16n) == True{} : Bool}) -> {Nat.is_lt(S.p2(M), Wd(l, M)) == False{} : Bool}:
  +k = Nat.sub(15n, M)
  +ek = Equal.trans(Nat, Nat.add(k, M), Nat.add(M, k), 15n, Arr.C4.Nat.add_comm(k, M), Arr.V.Sub.back(15n, M, Arr.BP.lt.succ.flip(M, 15n, hM)))
  +hQ = Equal.trans(Nat, S.p2(Nat.add(k, M)), S.p2(15n), P, Equal.cong(Nat, Nat, z => S.p2(z), Nat.add(k, M), 15n, ek), hP)
  +hW = Equal.trans(Bool, Nat.is_lt(P, Wd(l, Nat.add(k, M))), Nat.is_lt(P, Wd(l, 15n)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(P, Wd(l, z)), Nat.add(k, M), 15n, ek), W15.le(l, P, hv))
  KB(l, P, k, M, hQ, hW, Nat.is_lt(S.p2(M), Wd(l, M)), {==})

# Counting a prefix
# -----------------

def pk(+b: Bool) -> Nat:
  Bool.pick(Nat, b, 1n, 0n)

def hcnt.zero(+t: List<&2, Nat>, +x: Nat) -> {S.hcnt(t, 0n, x) == 0n : Nat}:
  match t:
    case Nil{}:
      {==}
    case Con{+h, +r}:
      {==}

# one more symbol counted
def hcnt.step(+l: List<&2, Nat>, +s: Nat, +x: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}) -> {S.hcnt(l, 1n+s, x) == Nat.add(S.hcnt(l, s, x), pk(Nat.is_eq(S.nth(l, s), x))) : Nat}:
  match l s:
    case Nil{} s:
      Arr.C1.Bool.clash.ft({S.hcnt([], 1n+s, x) == Nat.add(S.hcnt([], s, x), pk(Nat.is_eq(S.nth([], s), x))) : Nat}, Equal.trans(Bool, False{}, Nat.is_lt(s, 0n), True{}, Equal.sym(Bool, Nat.is_lt(s, 0n), False{}, Arr.V.Lt.no0(s)), hs))
    case Con{+h, +t} 0n:
      +P = pk(Nat.is_eq(h, x))
      Equal.trans(Nat, Nat.add(P, S.hcnt(t, 0n, x)), Nat.add(P, 0n), P, Equal.cong(Nat, Nat, z => Nat.add(P, z), S.hcnt(t, 0n, x), 0n, hcnt.zero(t, x)), Arr.C4.Nat.add_zero(P))
    case Con{+h, +t} 1n+(+j):
      +P = pk(Nat.is_eq(h, x))
      +Q = pk(Nat.is_eq(S.nth(t, j), x))
      Equal.trans(Nat, Nat.add(P, S.hcnt(t, 1n+j, x)), Nat.add(P, Nat.add(S.hcnt(t, j, x), Q)), Nat.add(Nat.add(P, S.hcnt(t, j, x)), Q),
        Equal.cong(Nat, Nat, z => Nat.add(P, z), S.hcnt(t, 1n+j, x), Nat.add(S.hcnt(t, j, x), Q), hcnt.step(t, j, x, hs)),
        Equal.sym(Nat, Nat.add(Nat.add(P, S.hcnt(t, j, x)), Q), Nat.add(P, Nat.add(S.hcnt(t, j, x), Q)), Arr.C4.Nat.add_assoc(P, S.hcnt(t, j, x), Q)))

# counting a longer prefix counts no fewer
def hcnt.mono(+l: List<&2, Nat>, +a: Nat, +b: Nat, +x: Nat, +h: {Nat.is_lt(b, a) == False{} : Bool}) -> {Nat.is_lt(S.hcnt(l, b, x), S.hcnt(l, a, x)) == False{} : Bool}:
  match l a b:
    case Nil{} a b:
      {==}
    case Con{+y, +t} 0n b:
      Arr.V.Lt.no0(S.hcnt(Con{y, t}, b, x))
    case Con{+y, +t} 1n+(+i) 0n:
      Arr.C1.Bool.clash.tf({Nat.is_lt(S.hcnt(Con{y, t}, 0n, x), S.hcnt(Con{y, t}, 1n+i, x)) == False{} : Bool}, h)
    case Con{+y, +t} 1n+(+i) 1n+(+j):
      +P = pk(Nat.is_eq(y, x))
      Equal.trans(Bool, Nat.is_lt(Nat.add(P, S.hcnt(t, j, x)), Nat.add(P, S.hcnt(t, i, x))), Nat.is_lt(S.hcnt(t, j, x), S.hcnt(t, i, x)), False{}, Arr.V.Lt.sh(P, S.hcnt(t, j, x), S.hcnt(t, i, x)), hcnt.mono(t, i, j, x, h))

def lt.le(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(b, 1n+a) == False{} : Bool}:
  match a b:
    case 0n 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 1n) == False{} : Bool}, h)
    case 0n 1n+(+y):
      Arr.V.Lt.no0(y)
    case 1n+(+x) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(0n, 2n+x) == False{} : Bool}, h)
    case 1n+(+x) 1n+(+y):
      lt.le(x, y, h)

def lt.succ.add(+a: Nat, +b: Nat) -> {Nat.is_lt(a, Nat.add(a, 1n+b)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+c):
      lt.succ.add(c, b)

# a live symbol's rank among its length is below that length's count
def rank.lt(+l: List<&2, Nat>, +s: Nat, +m: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hn: {S.nth(l, s) == 1n+m : Nat}) -> {Nat.is_lt(S.hcnt(l, s, 1n+m), S.hcount(l, 1n+m)) == True{} : Bool}:
  +L : Nat = 1n+m
  +e1 = hcnt.step(l, s, L, hs)
  +e2 = Equal.cong(Nat, Nat, z => Nat.add(S.hcnt(l, s, L), pk(Nat.is_eq(z, L))), S.nth(l, s), L, hn)
  +e3 = Equal.cong(Bool, Nat, c => Nat.add(S.hcnt(l, s, L), pk(c)), Nat.is_eq(L, L), True{}, eqr(L))
  +e = Equal.trans(Nat, S.hcnt(l, 1n+s, L), Nat.add(S.hcnt(l, s, L), pk(Nat.is_eq(S.nth(l, s), L))), Nat.add(S.hcnt(l, s, L), 1n), e1,
    Equal.trans(Nat, Nat.add(S.hcnt(l, s, L), pk(Nat.is_eq(S.nth(l, s), L))), Nat.add(S.hcnt(l, s, L), pk(Nat.is_eq(L, L))), Nat.add(S.hcnt(l, s, L), 1n), e2, e3))
  +mo = hcnt.mono(l, 1n+s, S.lenl(l), L, lt.le(s, S.lenl(l), hs))
  +lt1 = Equal.trans(Bool, Nat.is_lt(S.hcnt(l, s, L), S.hcnt(l, 1n+s, L)), Nat.is_lt(S.hcnt(l, s, L), Nat.add(S.hcnt(l, s, L), 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(S.hcnt(l, s, L), z), S.hcnt(l, 1n+s, L), Nat.add(S.hcnt(l, s, L), 1n), e), lt.succ.add(S.hcnt(l, s, L), 0n))
  lt.le.trans(S.hcnt(l, s, L), S.hcnt(l, 1n+s, L), S.hcnt(l, S.lenl(l), L), lt1, mo)

# so a live code of length L lies below Wd(L) <= 2^L
def code.lt.W(+l: List<&2, Nat>, +s: Nat, +m: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hn: {S.nth(l, s) == 1n+m : Nat}) -> {Nat.is_lt(S.hcode(l, s), Wd(l, 1n+m)) == True{} : Bool}:
  +F = S.hfirst(l, 1n+m)
  +r = rank.lt(l, s, m, hs, hn)
  +a = Equal.trans(Bool, Nat.is_lt(Nat.add(F, S.hcnt(l, s, 1n+m)), Nat.add(F, S.hcount(l, 1n+m))), Nat.is_lt(S.hcnt(l, s, 1n+m), S.hcount(l, 1n+m)), True{}, Arr.V.Lt.sh(F, S.hcnt(l, s, 1n+m), S.hcount(l, 1n+m)), r)
  +b = Equal.trans(Bool, Nat.is_lt(Nat.add(F, S.hcnt(l, s, 1n+m)), Wd(l, 1n+m)), Nat.is_lt(Nat.add(F, S.hcnt(l, s, 1n+m)), Nat.add(F, S.hcount(l, 1n+m))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(F, S.hcnt(l, s, 1n+m)), z), Wd(l, 1n+m), Nat.add(F, S.hcount(l, 1n+m)), Equal.sym(Nat, Nat.add(F, S.hcount(l, 1n+m)), Wd(l, 1n+m), W.eq(l, 1n+m))), a)
  %Equal.sym(Nat, S.nth(l, s), 1n+m, hn) : {Nat.is_lt(Nat.add(S.hfirst(l, _), S.hcnt(l, s, _)), Wd(l, 1n+m)) == True{} : Bool}
  b

def code.lt(+l: List<&2, Nat>, +P: Nat, +hP: {S.p2(15n) == P : Nat}, +hv: {S.hvalid(l, P) == True{} : Bool}, +s: Nat, +m: Nat, +hs: {Nat.is_lt(s, S.lenl(l)) == True{} : Bool}, +hn: {S.nth(l, s) == 1n+m : Nat}, +hm: {Nat.is_lt(m, 15n) == True{} : Bool}) -> {Nat.is_lt(S.hcode(l, s), S.p2(1n+m)) == True{} : Bool}:
  lt.le.trans(S.hcode(l, s), Wd(l, 1n+m), S.p2(1n+m), code.lt.W(l, s, m, hs, hn), kraft(l, P, hP, hv, 1n+m, hm))
