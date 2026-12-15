# Every distance SPEC.bend allows is at most 32768 (PAR-PLAN.md, used by
# lemma 2's converse): a distance code dc < 30 with its dist_extra(dc)
# extra bits f gives DIST_BASE[dc] + f, and RFC 1951's table has
# DIST_BASE[k] + 2^DIST_EXTRA[k] <= 32769 for each k (checked by
# computation, dtab), while f < 2^DIST_EXTRA[dc].
import Base
import ../../deflate/SPEC.bend as S
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ./lst.bend as Ls

# a bit list's value, least significant bit first
def val(+bs: List<&2, Bool>) -> Nat:
  match bs:
    case Nil{}:
      0n
    case Con{+b, +t}:
      match b:
        case False{}:
          Nat.double(val(t))
        case True{}:
          1n+Nat.double(val(t))

def dbl.lt(+a: Nat, +P: Nat, +h: {Nat.is_lt(a, P) == True{} : Bool}) -> {Nat.is_lt(Nat.double(a), Nat.double(P)) == True{} : Bool}:
  match a P:
    case a 0n:
      Nt.lt0.no({Nat.is_lt(Nat.double(a), 0n) == True{} : Bool}, a, h)
    case 0n 1n+(+q):
      {==}
    case 1n+(+b) 1n+(+q):
      dbl.lt(b, q, h)

def dbl1.lt(+a: Nat, +P: Nat, +h: {Nat.is_lt(a, P) == True{} : Bool}) -> {Nat.is_lt(1n+Nat.double(a), Nat.double(P)) == True{} : Bool}:
  match a P:
    case a 0n:
      Nt.lt0.no({Nat.is_lt(1n+Nat.double(a), 0n) == True{} : Bool}, a, h)
    case 0n 1n+(+q):
      {==}
    case 1n+(+b) 1n+(+q):
      dbl1.lt(b, q, h)

# a bit list's value is below 2^length
def val.lt(+ex: List<&2, Bool>) -> {Nat.is_lt(val(ex), Arr.AR.P2(List.length(&2, Bool, ex))) == True{} : Bool}:
  match ex:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match h:
        case False{}:
          dbl.lt(val(t), Arr.AR.P2(List.length(&2, Bool, t)), val.lt(t))
        case True{}:
          dbl1.lt(val(t), Arr.AR.P2(List.length(&2, Bool, t)), val.lt(t))

# 2 x as a Nat, when 2 x is below the bound B < 2^32
def two.x(+x: U32, +X: Nat, +hx: {U32.to_nat(x) == X : Nat}, +B: Nat, +hB: {Nat.is_lt(B, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}, +h: {Nat.is_lt(Nat.double(X), B) == True{} : Bool}) -> {U32.to_nat(U32.mul(2, x)) == Nat.double(X) : Nat}:
  +em = Equal.trans(Nat, Nat.add(U32.to_nat(x), Nat.add(U32.to_nat(x), 0n)), Nat.add(X, X), Nat.double(X),
    Equal.trans(Nat, Nat.add(U32.to_nat(x), Nat.add(U32.to_nat(x), 0n)), Nat.add(U32.to_nat(x), U32.to_nat(x)), Nat.add(X, X),
      Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(x), z), Nat.add(U32.to_nat(x), 0n), U32.to_nat(x), Arr.C4.Nat.add_zero(U32.to_nat(x))),
      Equal.cong(Nat, Nat, z => Nat.add(z, z), U32.to_nat(x), X, hx)),
    Equal.sym(Nat, Nat.double(X), Nat.add(X, X), Nt.dbl.add(X)))
  +hb = Nt.lt.rw(Nat.mul(U32.to_nat(2), U32.to_nat(x)), Nat.double(X), Arr.C4.Nat.up(32n, 1n), em, Arr.BP.lt.trans(Nat.double(X), B, Arr.C4.Nat.up(32n, 1n), h, hB))
  Equal.trans(Nat, U32.to_nat(U32.mul(2, x)), Nat.mul(U32.to_nat(2), U32.to_nat(x)), Nat.double(X), Nt.mulfit(2, x, hb), em)

def lt.pred(+x: Nat, +k: Nat, +h: {Nat.is_lt(1n+x, k) == True{} : Bool}) -> {Nat.is_lt(x, k) == True{} : Bool}:
  match x k:
    case x 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(x, 0n) == True{} : Bool}, h)
    case 0n 1n+(+j):
      {==}
    case 1n+(+y) 1n+(+j):
      lt.pred(y, j, h)

# SPEC's lsb, as a Nat: the list's value (fewer than 32 bits)
def lsb.nat(+ex: List<&2, Bool>, +hl: {Nat.is_lt(List.length(&2, Bool, ex), 32n) == True{} : Bool}) -> {U32.to_nat(S.lsb(ex)) == val(ex) : Nat}:
  match ex:
    case Nil{}:
      {==}
    case Con{+h, +t}:
      match h:
        case False{}:
          +x = S.lsb(t)
          +ih = lsb.nat(t, lt.pred(List.length(&2, Bool, t), 32n, hl))
          +B = Arr.AR.P2(1n+List.length(&2, Bool, t))
          +hB = Nt.p2up(1n+List.length(&2, Bool, t), 32n, hl)
          +h2 = dbl.lt(val(t), Arr.AR.P2(List.length(&2, Bool, t)), val.lt(t))
          +e2 = two.x(x, val(t), ih, B, hB, h2)
          +hs = Nt.lt.rw(Nat.add(U32.to_nat(0), U32.to_nat(U32.mul(2, x))), Nat.double(val(t)), Arr.C4.Nat.up(32n, 1n), e2, Arr.BP.lt.trans(Nat.double(val(t)), B, Arr.C4.Nat.up(32n, 1n), h2, hB))
          Equal.trans(Nat, U32.to_nat(U32.add(0, U32.mul(2, x))), U32.to_nat(U32.mul(2, x)), Nat.double(val(t)), Arr.BP.U.add(0, U32.mul(2, x), hs), e2)
        case True{}:
          +x = S.lsb(t)
          +ih = lsb.nat(t, lt.pred(List.length(&2, Bool, t), 32n, hl))
          +B = Arr.AR.P2(1n+List.length(&2, Bool, t))
          +hB = Nt.p2up(1n+List.length(&2, Bool, t), 32n, hl)
          +h1 = dbl1.lt(val(t), Arr.AR.P2(List.length(&2, Bool, t)), val.lt(t))
          +h2 = Arr.BP.lt.trans(Nat.double(val(t)), 1n+Nat.double(val(t)), B, Nt.lt.self(Nat.double(val(t))), h1)
          +e2 = two.x(x, val(t), ih, B, hB, h2)
          +hs = Nt.lt.rw(Nat.add(U32.to_nat(1), U32.to_nat(U32.mul(2, x))), 1n+Nat.double(val(t)), Arr.C4.Nat.up(32n, 1n), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.mul(2, x)), Nat.double(val(t)), e2), Arr.BP.lt.trans(1n+Nat.double(val(t)), B, Arr.C4.Nat.up(32n, 1n), h1, hB))
          Equal.trans(Nat, U32.to_nat(U32.add(1, U32.mul(2, x))), 1n+U32.to_nat(U32.mul(2, x)), 1n+Nat.double(val(t)), Arr.BP.U.add(1, U32.mul(2, x), hs), Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(U32.mul(2, x)), Nat.double(val(t)), e2))

# The table
# ---------

def E(+k: Nat) -> Nat:
  U32.to_nat(S.at(S.DIST_EXTRA(), k))

def cond(+k: Nat) -> Bool:
  Bool.and(Nat.is_le(Nat.add(U32.to_nat(S.at(S.DIST_BASE(), k)), Arr.AR.P2(E(k))), 32769n), Nat.is_lt(E(k), 32n))

# cond(m), ..., cond(m + n - 1)
def conds(n: Nat, +m: Nat) -> Bool:
  match n:
    case 0n:
      True{}
    case 1n+j:
      Bool.and(cond(m), conds(j, 1n+m))

def dtab() -> {conds(30n, 0n) == True{} : Bool}:
  {==}

def conds.get(n: Nat, +m: Nat, +i: Nat, +hi: {Nat.is_lt(i, n) == True{} : Bool}, +ha: {conds(n, m) == True{} : Bool}) -> {cond(Nat.add(i, m)) == True{} : Bool}:
  match n i:
    case 0n i:
      Nt.lt0.no({cond(Nat.add(i, m)) == True{} : Bool}, i, hi)
    case 1n+(+j) 0n:
      Arr.BP.and.l(cond(m), conds(j, 1n+m), ha)
    case 1n+(+j) 1n+(+p):
      +ih = conds.get(j, 1n+m, p, hi, Arr.BP.and.r(cond(m), conds(j, 1n+m), ha))
      +e = Ls.add.succ(p, m)
      %e : {cond(_) == True{} : Bool}
      ih

def cond.at(+k: Nat, +hk: {Nat.is_lt(k, 30n) == True{} : Bool}) -> {cond(k) == True{} : Bool}:
  +e = Arr.C4.Nat.add_zero(k)
  %e : {cond(_) == True{} : Bool}
  conds.get(30n, 0n, k, hk, dtab())

# Order facts
# -----------

def lt.addl(+c: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Nat.add(c, a), Nat.add(c, b)) == True{} : Bool}:
  match c:
    case 0n:
      h
    case 1n+(+p):
      lt.addl(p, a, b, h)

def lt.le0(+p: Nat, +q: Nat, +h1: {Nat.is_lt(p, q) == True{} : Bool}, +h2: {Nat.is_le(q, 0n) == True{} : Bool}) -> {Nat.is_le(1n+p, 0n) == True{} : Bool}:
  match q:
    case 0n:
      Nt.lt0.no({Nat.is_le(1n+p, 0n) == True{} : Bool}, p, h1)
    case 1n+(+r):
      Arr.C1.Bool.clash.ft({Nat.is_le(1n+p, 0n) == True{} : Bool}, h2)

# x < y <= 1 + z gives x <= z
def lt.le.pred(+x: Nat, +y: Nat, +z: Nat, +h1: {Nat.is_lt(x, y) == True{} : Bool}, +h2: {Nat.is_le(y, 1n+z) == True{} : Bool}) -> {Nat.is_le(x, z) == True{} : Bool}:
  match x y z:
    case x 0n z:
      Nt.lt0.no({Nat.is_le(x, z) == True{} : Bool}, x, h1)
    case 0n 1n+(+q) z:
      Ls.le0(z)
    case 1n+(+p) 1n+(+q) 0n:
      lt.le0(p, q, h1, h2)
    case 1n+(+p) 1n+(+q) 1n+(+r):
      lt.le.pred(p, q, r, h1, h2)

# Nat.is_le(a, b) == True gives Nat.is_lt(a, 1 + b) == True
def le.lt1(+a: Nat, +b: Nat, +h: {Nat.is_le(a, b) == True{} : Bool}) -> {Nat.is_lt(a, 1n+b) == True{} : Bool}:
  match a b:
    case 0n b:
      {==}
    case 1n+(+p) 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(1n+p, 1n) == True{} : Bool}, h)
    case 1n+(+p) 1n+(+q):
      le.lt1(p, q, h)

def big() -> {Nat.is_lt(32769n, Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  {==}

# B + f for a base B and extra bits f < 2^E with B + 2^E <= 32769
def leaf(+B: U32, +Ex: Nat, +f: U32, +F: Nat, +eF: {U32.to_nat(f) == F : Nat}, +hF: {Nat.is_lt(F, Arr.AR.P2(Ex)) == True{} : Bool}, +hBE: {Nat.is_le(Nat.add(U32.to_nat(B), Arr.AR.P2(Ex)), 32769n) == True{} : Bool}) -> {Nat.is_le(U32.to_nat(U32.add(B, f)), 32768n) == True{} : Bool}:
  +X = Nat.add(U32.to_nat(B), Arr.AR.P2(Ex))
  +h1 = lt.addl(U32.to_nat(B), F, Arr.AR.P2(Ex), hF)
  +eA = Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(B), z), U32.to_nat(f), F, eF)
  +h2 = Nt.lt.rw(Nat.add(U32.to_nat(B), U32.to_nat(f)), Nat.add(U32.to_nat(B), F), X, eA, h1)
  +hU = Arr.BP.lt.trans(Nat.add(U32.to_nat(B), U32.to_nat(f)), X, Arr.C4.Nat.up(32n, 1n), h2, Arr.BP.lt.trans(X, 32770n, Arr.C4.Nat.up(32n, 1n), le.lt1(X, 32769n, hBE), {==}))
  +eS = Equal.sym(Nat, U32.to_nat(U32.add(B, f)), Nat.add(U32.to_nat(B), U32.to_nat(f)), Arr.BP.U.add(B, f, hU))
  %eS : {Nat.is_le(_, 32768n) == True{} : Bool}
  lt.le.pred(Nat.add(U32.to_nat(B), U32.to_nat(f)), X, 32768n, h2, hBE)

# The bound
# ---------

def dist.le(+dc: U32, +f: U32, +b3: List<&2, Bool>, +b4: List<&2, Bool>, +hd: {U32.is_lt(dc, 30) == True{} : Bool}, +fb: S.Bits<S.dist_extra(dc), b3, f, b4>) -> {Nat.is_le(U32.to_nat(S.distance(dc, f)), 32768n) == True{} : Bool}:
  match fb:
    case S.Bits{+ex, +hn, +hb, +hv}:
      +k = U32.to_nat(dc)
      +hk = Equal.trans(Bool, Nat.is_lt(k, 30n), U32.is_lt(dc, 30), True{}, Equal.sym(Bool, U32.is_lt(dc, 30), Nat.is_lt(k, 30n), Arr.AR.u32.lt(dc, 30)), hd)
      +c = cond.at(k, hk)
      +hBE = Arr.BP.and.l(Nat.is_le(Nat.add(U32.to_nat(S.at(S.DIST_BASE(), k)), Arr.AR.P2(E(k))), 32769n), Nat.is_lt(E(k), 32n), c)
      +h32 = Arr.BP.and.r(Nat.is_le(Nat.add(U32.to_nat(S.at(S.DIST_BASE(), k)), Arr.AR.P2(E(k))), 32769n), Nat.is_lt(E(k), 32n), c)
      +hl = Equal.trans(Bool, Nat.is_lt(List.length(&2, Bool, ex), 32n), Nat.is_lt(E(k), 32n), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 32n), List.length(&2, Bool, ex), E(k), hn), h32)
      +eF = Equal.trans(Nat, U32.to_nat(f), U32.to_nat(S.lsb(ex)), val(ex), Equal.cong(U32, Nat, z => U32.to_nat(z), f, S.lsb(ex), Equal.sym(U32, S.lsb(ex), f, hv)), lsb.nat(ex, hl))
      +hF = Equal.trans(Bool, Nat.is_lt(val(ex), Arr.AR.P2(E(k))), Nat.is_lt(val(ex), Arr.AR.P2(List.length(&2, Bool, ex))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(val(ex), Arr.AR.P2(z)), E(k), List.length(&2, Bool, ex), Equal.sym(Nat, List.length(&2, Bool, ex), E(k), hn)), val.lt(ex))
      leaf(S.at(S.DIST_BASE(), k), E(k), f, val(ex), eF, hF, hBE)
