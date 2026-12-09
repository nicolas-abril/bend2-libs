# Decimal digit counts for any U32: Ustar.ndigits and Ustar.rec_len
# without closed big numbers (px.bend's PROP covers names under 4097 by
# cases). 10^k is PX.E10(k); bounds on 10^9 and 10^10 against 2^32 come
# from 10^3 <= 2^10 and 2^16 <= 10^5 (T10, L3, L5), so no big number is
# ever evaluated.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/nat.bend as Nt
import ../../proof-kit/lists.bend as Lk
import ../ustar.bend as Ustar
import ./px.bend as PX

# Powers of ten
# -------------

# x <= 10 x
def le.m10(x: Nat) -> {Nat.is_lt(x, 1n+Nat.mul(x, 10n)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.le.trans(p, Nat.mul(p, 10n), Nat.add(9n, Nat.mul(p, 10n)), le.m10(p), Nt.le.addl(9n, Nat.mul(p, 10n)))

# 2 x <= 10 x
def dbl.m10(x: Nat) -> {Nat.is_lt(Nat.double(x), 1n+Nat.mul(x, 10n)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.le.trans(Nat.double(p), Nat.mul(p, 10n), Nat.add(8n, Nat.mul(p, 10n)), dbl.m10(p), Nt.le.addl(8n, Nat.mul(p, 10n)))

# 10^a <= 10^(c + a)
def E10.le(c: Nat, +a: Nat) -> {Nat.is_lt(PX.E10(a), 1n+PX.E10(Nat.add(c, a))) == True{} : Bool}:
  match c:
    case 0n:
      Nt.le.refl(PX.E10(a))
    case 1n+(+q):
      Nt.le.trans(PX.E10(a), PX.E10(Nat.add(q, a)), Nat.mul(PX.E10(Nat.add(q, a)), 10n), E10.le(q, a), le.m10(PX.E10(Nat.add(q, a))))

# a <= b: 10^a <= 10^b
def E10.mono(+a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(PX.E10(a), 1n+PX.E10(b)) == True{} : Bool}:
  +c = Nat.sub(b, a)
  +e = Equal.trans(Nat, Nat.add(c, a), Nat.add(a, c), b, Arr.C4.Nat.add_comm(c, a), Arr.V.Sub.back(b, a, Nt.le.flip(a, b, h)))
  Nt.le.rwb(PX.E10(a), PX.E10(Nat.add(c, a)), PX.E10(b), Equal.cong(Nat, Nat, z => PX.E10(z), Nat.add(c, a), b, e), E10.le(c, a))

# n < 10^n
def E10.gt(n: Nat) -> {Nat.is_lt(n, PX.E10(n)) == True{} : Bool}:
  match n:
    case 0n:
      {==}
    case 1n+(+m):
      +X = PX.E10(m)
      +ih = E10.gt(m)
      +hx = Nt.le.lt(0n, m, X, {==}, ih)
      Nt.lt.le(Nat.double(X), 1n+m, Nat.mul(X, 10n), Nt.lt.s.dbl(1n+m, X, ih, hx), dbl.m10(X))

# x 10^k
def T10(k: Nat, x: Nat) -> Nat:
  match k:
    case 0n:
      x
    case 1n+p:
      Nat.mul(T10(p, x), 10n)

def T10.e(k: Nat) -> {T10(k, 1n) == PX.E10(k) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.mul(z, 10n), T10(p, 1n), PX.E10(p), T10.e(p))

def T10.add(k: Nat, +a: Nat, +b: Nat) -> {T10(k, Nat.add(a, b)) == Nat.add(T10(k, a), T10(k, b)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.trans(Nat, Nat.mul(T10(p, Nat.add(a, b)), 10n), Nat.mul(Nat.add(T10(p, a), T10(p, b)), 10n), Nat.add(Nat.mul(T10(p, a), 10n), Nat.mul(T10(p, b), 10n)), Equal.cong(Nat, Nat, z => Nat.mul(z, 10n), T10(p, Nat.add(a, b)), Nat.add(T10(p, a), T10(p, b)), T10.add(p, a, b)), Arr.V.Mul.add.l(T10(p, a), T10(p, b), 10n))

def T10.c(a: Nat, +b: Nat, +x: Nat) -> {T10(a, T10(b, x)) == T10(Nat.add(a, b), x) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.mul(z, 10n), T10(p, T10(b, x)), T10(Nat.add(p, b), x), T10.c(p, b, x))

# 10^3 x <= 2^10 x
def L3(x: Nat) -> {Nat.is_lt(T10(3n, x), 1n+Arr.C4.Nat.up(10n, x)) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      +s1 = Nt.add.le(T10(3n, 1n), T10(3n, p), Arr.C4.Nat.up(10n, 1n), Arr.C4.Nat.up(10n, p), {==}, L3(p))
      +s2 = Nt.le.rw(T10(3n, 1n+p), Nat.add(T10(3n, 1n), T10(3n, p)), Nat.add(Arr.C4.Nat.up(10n, 1n), Arr.C4.Nat.up(10n, p)), T10.add(3n, 1n, p), s1)
      Nt.le.rwb(T10(3n, 1n+p), Nat.add(Arr.C4.Nat.up(10n, 1n), Arr.C4.Nat.up(10n, p)), Arr.C4.Nat.up(10n, 1n+p), Equal.sym(Nat, Arr.C4.Nat.up(10n, Nat.add(1n, p)), Nat.add(Arr.C4.Nat.up(10n, 1n), Arr.C4.Nat.up(10n, p)), Arr.V.Up.add(10n, 1n, p)), s2)

# 2^k <= 10^j: 2^k x <= 10^j x
def UT(+k: Nat, +j: Nat, +hb: {Nat.is_lt(Arr.C4.Nat.up(k, 1n), 1n+T10(j, 1n)) == True{} : Bool}, x: Nat) -> {Nat.is_lt(Arr.C4.Nat.up(k, x), 1n+T10(j, x)) == True{} : Bool}:
  match x:
    case 0n:
      Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(k, 0n), 1n+T10(j, 0n)), Nat.is_lt(0n, 1n+T10(j, 0n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+T10(j, 0n)), Arr.C4.Nat.up(k, 0n), 0n, Arr.V.Up.zero(k)), {==})
    case 1n+(+p):
      +s1 = Nt.add.le(Arr.C4.Nat.up(k, 1n), Arr.C4.Nat.up(k, p), T10(j, 1n), T10(j, p), hb, UT(k, j, hb, p))
      +s2 = Nt.le.rw(Arr.C4.Nat.up(k, 1n+p), Nat.add(Arr.C4.Nat.up(k, 1n), Arr.C4.Nat.up(k, p)), Nat.add(T10(j, 1n), T10(j, p)), Arr.V.Up.add(k, 1n, p), s1)
      Nt.le.rwb(Arr.C4.Nat.up(k, 1n+p), Nat.add(T10(j, 1n), T10(j, p)), T10(j, 1n+p), Equal.sym(Nat, T10(j, Nat.add(1n, p)), Nat.add(T10(j, 1n), T10(j, p)), T10.add(j, 1n, p)), s2)

def up.le(+k: Nat, +a: Nat, +b: Nat, h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(k, a), 1n+Arr.C4.Nat.up(k, b)) == True{} : Bool}:
  Nt.nlt.le(Arr.C4.Nat.up(k, a), Arr.C4.Nat.up(k, b), Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(k, b), Arr.C4.Nat.up(k, a)), Nat.is_lt(b, a), False{}, Nt.upLt(k, b, a), Nt.le.flip(a, b, h)))

# 2^16 x <= 10^5 x (2^13 <= 10^4, 2^3 <= 10)
def L5(+x: Nat) -> {Nat.is_lt(Arr.C4.Nat.up(16n, x), 1n+T10(5n, x)) == True{} : Bool}:
  +Y = T10(4n, x)
  +h1 = Nt.le.trans(Arr.C4.Nat.up(3n, Arr.C4.Nat.up(13n, x)), Arr.C4.Nat.up(3n, Y), T10(1n, Y), up.le(3n, Arr.C4.Nat.up(13n, x), Y, UT(13n, 4n, {==}, x)), UT(3n, 1n, {==}, Y))
  +h2 = Nt.le.rwb(Arr.C4.Nat.up(3n, Arr.C4.Nat.up(13n, x)), T10(1n, Y), T10(5n, x), T10.c(1n, 4n, x), h1)
  Nt.le.rw(Arr.C4.Nat.up(16n, x), Arr.C4.Nat.up(3n, Arr.C4.Nat.up(13n, x)), T10(5n, x), Equal.sym(Nat, Arr.C4.Nat.up(3n, Arr.C4.Nat.up(13n, x)), Arr.C4.Nat.up(16n, x), Nt.upa(3n, 13n, x)), h2)

# 10^9 x <= 2^30 x
def B9.g(+x: Nat) -> {Nat.is_lt(T10(9n, x), 1n+Arr.C4.Nat.up(30n, x)) == True{} : Bool}:
  +A = T10(3n, x)
  +B = T10(3n, A)
  +C = T10(3n, B)
  +U1 = Arr.C4.Nat.up(10n, x)
  +U2 = Arr.C4.Nat.up(10n, U1)
  +U3 = Arr.C4.Nat.up(10n, U2)
  +hB = Nt.le.trans(B, Arr.C4.Nat.up(10n, A), U2, L3(A), up.le(10n, A, U1, L3(x)))
  +hC = Nt.le.trans(C, Arr.C4.Nat.up(10n, B), U3, L3(B), up.le(10n, B, U2, hB))
  +eC = Equal.trans(Nat, C, T10(6n, A), T10(9n, x), T10.c(3n, 3n, A), T10.c(6n, 3n, x))
  +eU = Equal.trans(Nat, U3, Arr.C4.Nat.up(20n, U1), Arr.C4.Nat.up(30n, x), Nt.upa(10n, 10n, U1), Nt.upa(20n, 10n, x))
  Nt.le.rwb(T10(9n, x), U3, Arr.C4.Nat.up(30n, x), eU, Nt.le.rw(T10(9n, x), C, U3, Equal.sym(Nat, C, T10(9n, x), eC), hC))

# 2^a < 2^b for a < b
def up.lt(+a: Nat, +b: Nat, h: {Nat.is_lt(a, b) == True{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(a, 1n), Arr.C4.Nat.up(b, 1n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(a), Arr.AR.P2(b)), Nat.is_lt(a, b), True{}, Lk.p2lt(a, b), h)

# 10^9 < 2^32
def B9() -> {Nat.is_lt(PX.E10(9n), Arr.C4.Nat.up(32n, 1n)) == True{} : Bool}:
  Nt.le.lt(PX.E10(9n), Arr.C4.Nat.up(30n, 1n), Arr.C4.Nat.up(32n, 1n), Nt.le.rw(PX.E10(9n), T10(9n, 1n), Arr.C4.Nat.up(30n, 1n), Equal.sym(Nat, T10(9n, 1n), PX.E10(9n), T10.e(9n)), B9.g(1n)), up.lt(30n, 32n, {==}))

# 2^32 x <= 10^10 x
def B10.g(+x: Nat) -> {Nat.is_lt(Arr.C4.Nat.up(32n, x), 1n+T10(10n, x)) == True{} : Bool}:
  +A = T10(5n, x)
  +W = Arr.C4.Nat.up(16n, Arr.C4.Nat.up(16n, x))
  +h1 = Nt.le.trans(W, Arr.C4.Nat.up(16n, A), T10(5n, A), up.le(16n, Arr.C4.Nat.up(16n, x), A, L5(x)), L5(A))
  +h2 = Nt.le.rwb(W, T10(5n, A), T10(10n, x), T10.c(5n, 5n, x), h1)
  Nt.le.rw(Arr.C4.Nat.up(32n, x), W, T10(10n, x), Equal.sym(Nat, W, Arr.C4.Nat.up(32n, x), Nt.upa(16n, 16n, x)), h2)

# 2^32 <= 10^10
def B10() -> {Nat.is_lt(Arr.C4.Nat.up(32n, 1n), 1n+PX.E10(10n)) == True{} : Bool}:
  Nt.le.rwb(Arr.C4.Nat.up(32n, 1n), T10(10n, 1n), PX.E10(10n), T10.e(10n), B10.g(1n))

# every U32 is below 10^10
def VB10(+v: U32) -> {Nat.is_lt(U32.to_nat(v), PX.E10(10n)) == True{} : Bool}:
  Nt.lt.le(Arr.C4.Nat.up(32n, 1n), U32.to_nat(v), PX.E10(10n), Nt.u.val(v), B10())

# Digit counts
# ------------

# ndigits as a loop: k tests left, d digits so far, P = 10^(d - 1); the
# next test is against P 10 (computed only when there is one)
def ndq(k: Nat, +d: U32, +P: U32, +v: U32) -> U32:
  match k:
    case 0n:
      d
    case 1n+q:
      Ustar.pick(U32.is_lt(v, (P * 10 : U32)), d, ndq(q, (d + 1 : U32), (P * 10 : U32), v))

# 1 + R0 digits are not too many for V: 10^R0 <= V, or R0 = 0
def dlo(R0: Nat, V: Nat) -> Bool:
  match R0:
    case 0n:
      True{}
    case 1n+q:
      Bool.not(Nat.is_lt(V, PX.E10(1n+q)))

# r is V's digit count, 1 + R0: 10^R0 <= V (dlo) < 10^(1 + R0), R0 < 10
type NDX<-r: U32, -V: Nat> is Data:
  NDX{R0: Nat, hr: {U32.to_nat(r) == 1n+R0 : Nat}, h9: {Nat.is_lt(R0, 10n) == True{} : Bool}, hl: {dlo(R0, V) == True{} : Bool}, hh: {Nat.is_lt(V, PX.E10(1n+R0)) == True{} : Bool}}

# V not below 10^(1 + D0): dlo(1 + D0, V)
def dlo.s(+V: Nat, +X: Nat, +D0: Nat, +eX: {X == PX.E10(1n+D0) : Nat}, +h: {Nat.is_lt(V, X) == False{} : Bool}) -> {dlo(1n+D0, V) == True{} : Bool}:
  +h2 = Equal.trans(Bool, Nat.is_lt(V, PX.E10(1n+D0)), Nat.is_lt(V, X), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(V, z), PX.E10(1n+D0), X, Equal.sym(Nat, X, PX.E10(1n+D0), eX)), h)
  Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(V, PX.E10(1n+D0)), False{}, h2)

def ND.hD(+q: Nat, +D0: Nat, +hk: {Nat.add(1n+q, D0) == 9n : Nat}) -> {Nat.is_lt(D0, 9n) == True{} : Bool}:
  Nt.lt.sub2(D0, 9n, 1n+Nat.add(q, D0), Equal.sym(Nat, 1n+Nat.add(q, D0), 9n, hk), Nt.le.addl(q, D0))

# 10 P = 10^(1 + D0), with no wrap for D0 < 9
def ND.hp(+P: U32, +D0: Nat, +hP: {U32.to_nat(P) == PX.E10(D0) : Nat}, +hD: {Nat.is_lt(D0, 9n) == True{} : Bool}) -> {U32.to_nat((P * 10 : U32)) == PX.E10(1n+D0) : Nat}:
  +hb = Nt.le.lt(PX.E10(1n+D0), PX.E10(9n), Arr.C4.Nat.up(32n, 1n), E10.mono(1n+D0, 9n, hD), B9())
  +em = Equal.cong(Nat, Nat, z => Nat.mul(z, 10n), U32.to_nat(P), PX.E10(D0), hP)
  Equal.trans(Nat, U32.to_nat((P * 10 : U32)), Nat.mul(U32.to_nat(P), U32.to_nat(10)), PX.E10(1n+D0), Nt.mulfit(P, 10, Nt.lt.sub(Nat.mul(U32.to_nat(P), U32.to_nat(10)), PX.E10(1n+D0), Arr.C4.Nat.up(32n, 1n), em, hb)), em)

# below 10 P: 1 + D0 digits
def ND.t(+d: U32, +P: U32, +v: U32, +D0: Nat, +hd: {U32.to_nat(d) == 1n+D0 : Nat}, +hD: {Nat.is_lt(D0, 9n) == True{} : Bool}, +hp: {U32.to_nat((P * 10 : U32)) == PX.E10(1n+D0) : Nat}, +hlo: {dlo(D0, U32.to_nat(v)) == True{} : Bool}, +e: {U32.is_lt(v, (P * 10 : U32)) == True{} : Bool}) -> NDX<d, U32.to_nat(v)>:
  +hh = Nt.lt.sub2(U32.to_nat(v), PX.E10(1n+D0), U32.to_nat((P * 10 : U32)), Equal.sym(Nat, U32.to_nat((P * 10 : U32)), PX.E10(1n+D0), hp), Nt.u.lt(v, (P * 10 : U32), e))
  NDX{D0, hd, Nt.lt.succ(D0, 9n, hD), hlo, hh}

# the tests left: q after this one (against 10 P), d digits so far
def NDR.g(q: Nat, +d: U32, +P: U32, +v: U32, +D0: Nat, +hd: {U32.to_nat(d) == 1n+D0 : Nat}, +hP: {U32.to_nat(P) == PX.E10(D0) : Nat}, +hk: {Nat.add(1n+q, D0) == 9n : Nat}, +hlo: {dlo(D0, U32.to_nat(v)) == True{} : Bool}, b: Bool, +e: {U32.is_lt(v, (P * 10 : U32)) == b : Bool}) -> NDX<Ustar.pick(b, d, ndq(q, (d + 1 : U32), (P * 10 : U32), v)), U32.to_nat(v)>:
  match q:
    case 0n:
      match b:
        case True{}:
          +hD = ND.hD(0n, D0, hk)
          ND.t(d, P, v, D0, hd, hD, ND.hp(P, D0, hP, hD), hlo, e)
        case False{}:
          +hD = ND.hD(0n, D0, hk)
          +hp = ND.hp(P, D0, hP, hD)
          +e8 = Equal.cong(Nat, Nat, z => Arr.V.Pred(z), 1n+D0, 9n, hk)
          +hr = Nt.succ.gen(d, 1n+D0, hd, Nt.lt.le(11n, 2n+D0, Arr.C4.Nat.up(32n, 1n), hD, {==}))
          +hl = dlo.s(U32.to_nat(v), U32.to_nat((P * 10 : U32)), D0, hp, Nt.u.nlt(v, (P * 10 : U32), e))
          +hh = Nt.lt.sub2(U32.to_nat(v), PX.E10(2n+D0), PX.E10(10n), Equal.cong(Nat, Nat, z => PX.E10(2n+z), D0, 8n, e8), VB10(v))
          NDX{1n+D0, hr, hD, hl, hh}
    case 1n+(+q2):
      match b:
        case True{}:
          +hD = ND.hD(1n+q2, D0, hk)
          ND.t(d, P, v, D0, hd, hD, ND.hp(P, D0, hP, hD), hlo, e)
        case False{}:
          +hD = ND.hD(1n+q2, D0, hk)
          +p = (P * 10 : U32)
          +hp = ND.hp(P, D0, hP, hD)
          +hd2 = Nt.succ.gen(d, 1n+D0, hd, Nt.lt.le(11n, 2n+D0, Arr.C4.Nat.up(32n, 1n), hD, {==}))
          +hk2 = Equal.trans(Nat, Nat.add(1n+q2, 1n+D0), 2n+Nat.add(q2, D0), 9n, Equal.cong(Nat, Nat, z => 1n+z, Nat.add(q2, 1n+D0), 1n+Nat.add(q2, D0), Arr.C4.Nat.add_succ(q2, D0)), hk)
          +hl2 = dlo.s(U32.to_nat(v), U32.to_nat(p), D0, hp, Nt.u.nlt(v, p, e))
          NDR.g(q2, (d + 1 : U32), p, v, 1n+D0, hd2, hp, hk2, hl2, U32.is_lt(v, (p * 10 : U32)), {==})

# v's digit count
def ND(+v: U32) -> NDX<Ustar.ndigits(v), U32.to_nat(v)>:
  NDR.g(8n, 1, 1, v, 0n, {==}, {==}, {==}, {==}, U32.is_lt(v, (1 * 10 : U32)), {==})

# R0 < S0 is impossible when V < 10^(1 + R0) and 10^S0 <= V
def UNQ(S0: Nat, +R0: Nat, +V: Nat, +hR: {Nat.is_lt(V, PX.E10(1n+R0)) == True{} : Bool}, +lS: {dlo(S0, V) == True{} : Bool}, b: Bool, +e: {Nat.is_lt(R0, S0) == b : Bool}) -> {b == False{} : Bool}:
  match S0:
    case 0n:
      Equal.trans(Bool, b, Nat.is_lt(R0, 0n), False{}, Equal.sym(Bool, Nat.is_lt(R0, 0n), b, e), Arr.V.Lt.no0(R0))
    case 1n+(+s):
      match b:
        case False{}:
          {==}
        case True{}:
          +hv = Nt.lt.le(PX.E10(1n+R0), V, PX.E10(1n+s), hR, E10.mono(1n+R0, 1n+s, e))
          +nf = Nt.not.t(Nat.is_lt(V, PX.E10(1n+s)), Equal.sym(Bool, Bool.not(Nat.is_lt(V, PX.E10(1n+s))), True{}, lS))
          Arr.C1.Bool.clash.ft({True{} == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(V, PX.E10(1n+s)), True{}, Equal.sym(Bool, Nat.is_lt(V, PX.E10(1n+s)), False{}, nf), hv))

# dlo holds for anything larger
def DLM(R0: Nat, +V: Nat, +W: Nat, +h: {dlo(R0, V) == True{} : Bool}, +hvw: {Nat.is_lt(V, 1n+W) == True{} : Bool}) -> {dlo(R0, W) == True{} : Bool}:
  match R0:
    case 0n:
      {==}
    case 1n+(+q):
      +nf = Nt.not.t(Nat.is_lt(V, PX.E10(1n+q)), Equal.sym(Bool, Bool.not(Nat.is_lt(V, PX.E10(1n+q))), True{}, h))
      Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(W, PX.E10(1n+q)), False{}, PX.ge.tr(W, V, PX.E10(1n+q), Nt.le.flip(V, W, hvw), nf))

# dlo for fewer digits
def DLK(K0: Nat, R: Nat, +V: Nat, +h: {dlo(K0, V) == True{} : Bool}, +hRK: {Nat.is_lt(R, 1n+K0) == True{} : Bool}) -> {dlo(R, V) == True{} : Bool}:
  match K0, R:
    case k, 0n:
      {==}
    case 0n, 1n+r:
      Arr.C1.Bool.clash.ft({dlo(1n+r, V) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(r, 0n), True{}, Equal.sym(Bool, Nat.is_lt(r, 0n), False{}, Arr.V.Lt.no0(r)), hRK))
    case 1n+(+k), 1n+(+r):
      +nf = Nt.not.t(Nat.is_lt(V, PX.E10(1n+k)), Equal.sym(Bool, Bool.not(Nat.is_lt(V, PX.E10(1n+k))), True{}, h))
      +hm = Nt.le.flip(PX.E10(1n+r), PX.E10(1n+k), E10.mono(1n+r, 1n+k, hRK))
      Equal.cong(Bool, Bool, z => Bool.not(z), Nat.is_lt(V, PX.E10(1n+r)), False{}, PX.ge.tr(V, PX.E10(1n+k), PX.E10(1n+r), nf, hm))

# rec_len's result L: its digit count 1 + R0, L = 1 + R0 + b, L < 10^(1 + R0)
type RLX<-b: U32, -L: U32> is Data:
  RLX{R0: Nat, hr: {U32.to_nat(Ustar.ndigits(L)) == 1n+R0 : Nat}, hl: {U32.to_nat(L) == Nat.add(1n+R0, U32.to_nat(b)) : Nat}, hh: {Nat.is_lt(U32.to_nat(L), PX.E10(1n+R0)) == True{} : Bool}}

# D0 < K0 when not K0 < D0 and the counts differ
def GTK(+D0: Nat, +K0: Nat, x: Bool, +ex: {Nat.is_lt(D0, K0) == x : Bool}, +nlt: {Nat.is_lt(K0, D0) == False{} : Bool}, +u: U32, +w: U32, +hu: {U32.to_nat(u) == 1n+K0 : Nat}, +hw: {U32.to_nat(w) == 1n+D0 : Nat}, +ne: {U32.is_eq(u, w) == False{} : Bool}) -> {x == True{} : Bool}:
  match x:
    case True{}:
      {==}
    case False{}:
      +eKD = Nt.antisym(K0, D0, nlt, ex)
      +euw = Nt.uinj(u, w, Equal.trans(Nat, U32.to_nat(u), 1n+K0, U32.to_nat(w), hu, Equal.trans(Nat, 1n+K0, 1n+D0, U32.to_nat(w), Equal.cong(Nat, Nat, z => 1n+z, K0, D0, eKD), Equal.sym(Nat, U32.to_nat(w), 1n+D0, hw))))
      +t = Equal.trans(Bool, U32.is_eq(u, w), U32.is_eq(w, w), True{}, Equal.cong(U32, Bool, z => U32.is_eq(z, w), u, w, euw), Nt.ueqr(w))
      Arr.C1.Bool.clash.ft({False{} == True{} : Bool}, Equal.trans(Bool, False{}, U32.is_eq(u, w), True{}, Equal.sym(Bool, U32.is_eq(u, w), False{}, ne), t))

# U32 sums without wrap, below Bd(Dd)
def UADD(+a: U32, +c: U32, +X: Nat, +eX: {Nat.add(U32.to_nat(a), U32.to_nat(c)) == X : Nat}, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +hX: {Nat.is_lt(X, Lk.Bd(Dd)) == True{} : Bool}) -> {U32.to_nat((a + c : U32)) == X : Nat}:
  +hu = Arr.BP.lt.trans(X, Lk.Bd(Dd), Arr.C4.Nat.up(32n, 1n), hX, Lk.Bd.lt(Dd, h2))
  Equal.trans(Nat, U32.to_nat((a + c : U32)), Nat.add(U32.to_nat(a), U32.to_nat(c)), X, Arr.BP.U.add(a, c, Nt.lt.sub(Nat.add(U32.to_nat(a), U32.to_nat(c)), X, Arr.C4.Nat.up(32n, 1n), eX, hu)), eX)

def USUC(+l: U32, +X: Nat, +eL: {U32.to_nat(l) == X : Nat}, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +hX: {Nat.is_lt(1n+X, Lk.Bd(Dd)) == True{} : Bool}) -> {U32.to_nat((l + 1 : U32)) == 1n+X : Nat}:
  Nt.succ.gen(l, X, eL, Arr.BP.lt.trans(1n+X, Lk.Bd(Dd), Arr.C4.Nat.up(32n, 1n), hX, Lk.Bd.lt(Dd, h2)))

def RL.c(+b: U32, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(U32.to_nat(b), 11n), Lk.Bd(Dd)) == True{} : Bool}, nb: NDX<Ustar.ndigits(b), U32.to_nat(b)>, nl: NDX<Ustar.ndigits((b + Ustar.ndigits(b) : U32)), U32.to_nat((b + Ustar.ndigits(b) : U32))>, nl1: NDX<Ustar.ndigits(((b + Ustar.ndigits(b) : U32) + 1 : U32)), U32.to_nat(((b + Ustar.ndigits(b) : U32) + 1 : U32))>, c: Bool, +e: {U32.is_eq(Ustar.ndigits((b + Ustar.ndigits(b) : U32)), Ustar.ndigits(b)) == c : Bool}) -> RLX<b, Ustar.pick(c, (b + Ustar.ndigits(b) : U32), ((b + Ustar.ndigits(b) : U32) + 1 : U32))>:
  match nb, nl, nl1, c:
    case NDX{+D0, +hd, +h9, +hl, +hh}, NDX{+K0, +hk, +k9, +kl, +kh}, NDX{+J0, +hj, +j9, +jl, +jh}, True{}:
      +d = Ustar.ndigits(b)
      +l = (b + d : U32)
      +B = U32.to_nat(b)
      +hbd = Arr.BP.lt.trans(Nat.add(B, 1n+D0), Nat.add(B, 11n), Lk.Bd(Dd), Nt.lt.addl(B, 1n+D0, 11n, h9), hB)
      +eD = Equal.cong(Nat, Nat, z => Nat.add(B, z), U32.to_nat(d), 1n+D0, hd)
      +eL = UADD(b, d, Nat.add(B, 1n+D0), eD, Dd, h2, hbd)
      +eq = Nt.ueq(Ustar.ndigits(l), d, e)
      +e1 = Equal.trans(Nat, U32.to_nat(Ustar.ndigits(l)), U32.to_nat(d), 1n+D0, Equal.cong(U32, Nat, z => U32.to_nat(z), Ustar.ndigits(l), d, eq), hd)
      +eK = Equal.cong(Nat, Nat, z => Arr.V.Pred(z), 1n+K0, 1n+D0, Equal.trans(Nat, 1n+K0, U32.to_nat(Ustar.ndigits(l)), 1n+D0, Equal.sym(Nat, U32.to_nat(Ustar.ndigits(l)), 1n+K0, hk), e1))
      +hh2 = Nt.lt.sub2(U32.to_nat(l), PX.E10(1n+D0), PX.E10(1n+K0), Equal.cong(Nat, Nat, z => PX.E10(1n+z), D0, K0, Equal.sym(Nat, K0, D0, eK)), kh)
      RLX{D0, e1, Equal.trans(Nat, U32.to_nat(l), Nat.add(B, 1n+D0), Nat.add(1n+D0, B), eL, Arr.C4.Nat.add_comm(B, 1n+D0)), hh2}
    case NDX{+D0, +hd, +h9, +hl, +hh}, NDX{+K0, +hk, +k9, +kl, +kh}, NDX{+J0, +hj, +j9, +jl, +jh}, False{}:
      +d = Ustar.ndigits(b)
      +l = (b + d : U32)
      +B = U32.to_nat(b)
      +P = PX.E10(1n+D0)
      +hbd = Arr.BP.lt.trans(Nat.add(B, 1n+D0), Nat.add(B, 11n), Lk.Bd(Dd), Nt.lt.addl(B, 1n+D0, 11n, h9), hB)
      +eD = Equal.cong(Nat, Nat, z => Nat.add(B, z), U32.to_nat(d), 1n+D0, hd)
      +eL = UADD(b, d, Nat.add(B, 1n+D0), eD, Dd, h2, hbd)
      +hBl = Nt.le.rwb(B, Nat.add(B, 1n+D0), U32.to_nat(l), Equal.sym(Nat, U32.to_nat(l), Nat.add(B, 1n+D0), eL), Nt.le.addr(B, 1n+D0))
      +nKD = UNQ(D0, K0, U32.to_nat(l), kh, DLM(D0, B, U32.to_nat(l), hl, hBl), Nat.is_lt(K0, D0), {==})
      +hDK = GTK(D0, K0, Nat.is_lt(D0, K0), {==}, nKD, Ustar.ndigits(l), d, hk, hd, e)
      +hD9 = Nt.lt.le(K0, D0, 9n, hDK, k9)
      +X = Nat.add(B, 1n+D0)
      +eL1 = USUC(l, X, eL, Dd, h2, Nt.lt.sub(1n+X, Nat.add(B, 2n+D0), Lk.Bd(Dd), Equal.sym(Nat, Nat.add(B, 2n+D0), 1n+X, Arr.C4.Nat.add_succ(B, 1n+D0)), Arr.BP.lt.trans(Nat.add(B, 2n+D0), Nat.add(B, 11n), Lk.Bd(Dd), Nt.lt.addl(B, 2n+D0, 11n, hD9), hB)))
      +L1 = U32.to_nat((l + 1 : U32))
      +hX2 = Nt.lt.le(Nat.double(P), Nat.add(1n+B, 1n+D0), Nat.mul(P, 10n), Nt.addlt(1n+B, 1n+D0, P, hh, E10.gt(1n+D0)), dbl.m10(P))
      +hL1 = Nt.lt.sub(L1, 1n+X, PX.E10(2n+D0), eL1, hX2)
      +hlo1 = DLM(1n+D0, U32.to_nat(l), L1, DLK(K0, 1n+D0, U32.to_nat(l), kl, hDK), Nt.le.rwb(U32.to_nat(l), 1n+U32.to_nat(l), L1, Equal.trans(Nat, 1n+U32.to_nat(l), 1n+X, L1, Equal.cong(Nat, Nat, z => 1n+z, U32.to_nat(l), X, eL), Equal.sym(Nat, L1, 1n+X, eL1)), Nt.le.addl(1n, U32.to_nat(l))))
      +n1 = UNQ(1n+D0, J0, L1, jh, hlo1, Nat.is_lt(J0, 1n+D0), {==})
      +n2 = UNQ(J0, 1n+D0, L1, hL1, jl, Nat.is_lt(1n+D0, J0), {==})
      +eJ = Nt.antisym(J0, 1n+D0, n1, n2)
      +hr = Equal.trans(Nat, U32.to_nat(Ustar.ndigits((l + 1 : U32))), 1n+J0, 2n+D0, hj, Equal.cong(Nat, Nat, z => 1n+z, J0, 1n+D0, eJ))
      +ea = Equal.trans(Nat, 1n+X, 2n+Nat.add(B, D0), 2n+Nat.add(D0, B), Equal.cong(Nat, Nat, z => 1n+z, X, 1n+Nat.add(B, D0), Arr.C4.Nat.add_succ(B, D0)), Equal.cong(Nat, Nat, z => 2n+z, Nat.add(B, D0), Nat.add(D0, B), Arr.C4.Nat.add_comm(B, D0)))
      RLX{1n+D0, hr, Equal.trans(Nat, L1, 1n+X, 2n+Nat.add(D0, B), eL1, ea), hL1}

# rec_len(b) for any b with room for 11 more below Bd(Dd)
def RLN(+b: U32, +Dd: Nat, +h2: {Nat.is_lt(2n+Dd, 32n) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(U32.to_nat(b), 11n), Lk.Bd(Dd)) == True{} : Bool}) -> RLX<b, Ustar.rec_len(b)>:
  +l = (b + Ustar.ndigits(b) : U32)
  RL.c(b, Dd, h2, hB, ND(b), ND(l), ND((l + 1 : U32)), U32.is_eq(Ustar.ndigits(l), Ustar.ndigits(b)), {==})
