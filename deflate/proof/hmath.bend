# Huffman layer, the arithmetic of canonical codes (pure Nat, over
# spec.bend's definitions). Wd(l, L) = hfirst(l, L) + hcount(l, L): the
# codes of length L run from hfirst to Wd, and Kraft's inequality is
# Wd(l, L) <= 2^L for every L <= 15.
import Base
import ./spec.bend as S
import ./array.bend as Arr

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

# Kraft's inequality from spec.bend's level-wise form: with f codes free at
# level L, f + Wd(L) = 2^L, so every Wd(L) is at most 2^L
def le.add.l(+a: Nat, +b: Nat) -> {Nat.is_lt(Nat.add(a, b), b) == False{} : Bool}:
  %Arr.C4.Nat.add_comm(b, a) : {Nat.is_lt(_, b) == False{} : Bool}
  Arr.V.Ge.add(b, a)

def not.t(+b: Bool, +h: {Bool.not(b) == True{} : Bool}) -> {b == False{} : Bool}:
  match b:
    case False{}:
      {==}
    case True{}:
      Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, h)

def le.flip(+x: Nat, +y: Nat, +h: {Nat.is_le(x, y) == True{} : Bool}) -> {Nat.is_lt(y, x) == False{} : Bool}:
  not.t(Nat.is_lt(y, x), Equal.trans(Bool, Bool.not(Nat.is_lt(y, x)), Nat.is_le(x, y), True{}, Equal.sym(Bool, Nat.is_le(x, y), Bool.not(Nat.is_lt(y, x)), Arr.V.Le.lt(x, y)), h))

def free.step(+f: Nat, +W: Nat, +C: Nat, +P: Nat, +hc: {Nat.is_le(C, Nat.double(f)) == True{} : Bool}, +hinv: {Nat.add(f, W) == P : Nat}) -> {Nat.add(Nat.sub(Nat.double(f), C), Nat.add(Nat.double(W), C)) == Nat.double(P) : Nat}:
  +D = Nat.double(f)
  +R = Nat.sub(D, C)
  +e1 = Equal.cong(Nat, Nat, z => Nat.add(R, z), Nat.add(Nat.double(W), C), Nat.add(C, Nat.double(W)), Arr.C4.Nat.add_comm(Nat.double(W), C))
  +e2 = Equal.sym(Nat, Nat.add(Nat.add(R, C), Nat.double(W)), Nat.add(R, Nat.add(C, Nat.double(W))), Arr.C4.Nat.add_assoc(R, C, Nat.double(W)))
  +e3 = Equal.cong(Nat, Nat, z => Nat.add(z, Nat.double(W)), Nat.add(R, C), D, Equal.trans(Nat, Nat.add(R, C), Nat.add(C, R), D, Arr.C4.Nat.add_comm(R, C), Arr.V.Sub.back(D, C, le.flip(C, D, hc))))
  +e4 = Equal.sym(Nat, Nat.double(Nat.add(f, W)), Nat.add(D, Nat.double(W)), Arr.C4.Nat.double_add(f, W))
  +e5 = Equal.cong(Nat, Nat, z => Nat.double(z), Nat.add(f, W), P, hinv)
  Equal.trans(Nat, Nat.add(R, Nat.add(Nat.double(W), C)), Nat.add(R, Nat.add(C, Nat.double(W))), Nat.double(P), e1,
    Equal.trans(Nat, Nat.add(R, Nat.add(C, Nat.double(W))), Nat.add(Nat.add(R, C), Nat.double(W)), Nat.double(P), e2,
      Equal.trans(Nat, Nat.add(Nat.add(R, C), Nat.double(W)), Nat.add(D, Nat.double(W)), Nat.double(P), e3,
        Equal.trans(Nat, Nat.add(D, Nat.double(W)), Nat.double(Nat.add(f, W)), Nat.double(P), e4, e5))))

def KO(+l: List<&2, Nat>, +k: Nat, +L: Nat, +f: Nat, +hok: {S.kok(l, k, 1n+L, f) == True{} : Bool}, +hinv: {Nat.add(f, Wd(l, L)) == S.p2(L) : Nat}, +j: Nat, +hj: {Nat.is_lt(j, 1n+k) == True{} : Bool}) -> {Nat.is_lt(S.p2(Nat.add(j, L)), Wd(l, Nat.add(j, L))) == False{} : Bool}:
  match k j:
    case k 0n:
      %hinv : {Nat.is_lt(_, Wd(l, L)) == False{} : Bool}
      le.add.l(f, Wd(l, L))
    case 0n 1n+(+i):
      Arr.C1.Bool.clash.tf({Nat.is_lt(S.p2(Nat.add(1n+i, L)), Wd(l, Nat.add(1n+i, L))) == False{} : Bool}, Equal.trans(Bool, True{}, Nat.is_lt(i, 0n), False{}, Equal.sym(Bool, Nat.is_lt(i, 0n), True{}, hj), Arr.V.Lt.no0(i)))
    case 1n+(+q) 1n+(+i):
      +C = S.hcount(l, 1n+L)
      +hc = Arr.BP.and.l(Nat.is_le(C, Nat.double(f)), S.kok(l, q, 1n+(1n+L), Nat.sub(Nat.double(f), C)), hok)
      +hr = Arr.BP.and.r(Nat.is_le(C, Nat.double(f)), S.kok(l, q, 1n+(1n+L), Nat.sub(Nat.double(f), C)), hok)
      +hi = free.step(f, Wd(l, L), C, S.p2(L), hc, hinv)
      +ih = KO(l, q, 1n+L, Nat.sub(Nat.double(f), C), hr, hi, i, hj)
      +ea = Arr.C4.Nat.add_succ(i, L)
      %ea : {Nat.is_lt(S.p2(_), Wd(l, _)) == False{} : Bool}
      ih

# Kraft: every Wd(l, M) <= 2^M, M <= 15
def kraft(+l: List<&2, Nat>, +hv: {S.hvalid(l) == True{} : Bool}, +M: Nat, +hM: {Nat.is_lt(M, 16n) == True{} : Bool}) -> {Nat.is_lt(S.p2(M), Wd(l, M)) == False{} : Bool}:
  +hok = Arr.BP.and.r(S.all_le15(l), S.kok(l, 15n, 1n, 1n), hv)
  +r = KO(l, 15n, 0n, 1n, hok, {==}, M, hM)
  %Arr.C4.Nat.add_zero(M) : {Nat.is_lt(S.p2(_), Wd(l, _)) == False{} : Bool}
  r
