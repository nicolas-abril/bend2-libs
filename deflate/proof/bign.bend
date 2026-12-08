# Closed big-Nat facts without computing them: the output bound's
# constants (2^24, 2^25, 67 (2^18 + 11) + 16, ...) are unary Nats of
# millions of nodes, so {==} on them takes minutes. These lemmas move a
# fact to 2^k x form generically, so only small numbers are compared.
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/lists.bend as Lk
import ./chunks2.bend as C2
import ../../proof-kit/nat.bend as Nt

# x <= x
def lrefl(+x: Nat) -> {Nat.is_lt(x, 1n+x) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+p):
      lrefl(p)

# 2^k a < 2^k b iff a < b
def upLt(+k: Nat, +a: Nat, +b: Nat) -> {Nat.is_lt(Arr.C4.Nat.up(k, a), Arr.C4.Nat.up(k, b)) == Nat.is_lt(a, b) : Bool}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.trans(Bool, Nat.is_lt(Nat.double(Arr.C4.Nat.up(q, a)), Nat.double(Arr.C4.Nat.up(q, b))), Nat.is_lt(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b)), Nat.is_lt(a, b), Arr.BP.dbl.lt(Arr.C4.Nat.up(q, a), Arr.C4.Nat.up(q, b)), upLt(q, a, b))

# up a (up b x) = up (a + b) x
def upa(+a: Nat, +b: Nat, +x: Nat) -> {Arr.C4.Nat.up(a, Arr.C4.Nat.up(b, x)) == Arr.C4.Nat.up(Nat.add(a, b), x) : Nat}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(p, Arr.C4.Nat.up(b, x)), Arr.C4.Nat.up(Nat.add(p, b), x), upa(p, b, x))

# 2^(a + b) = 2^a 2^b
def P2s(+a: Nat, +b: Nat) -> {Arr.AR.P2(Nat.add(a, b)) == Arr.C4.Nat.up(a, Arr.C4.Nat.up(b, 1n)) : Nat}:
  Equal.sym(Nat, Arr.C4.Nat.up(a, Arr.C4.Nat.up(b, 1n)), Arr.C4.Nat.up(Nat.add(a, b), 1n), upa(a, b, 1n))

# Bd(d) = 2^d 4
def Bd4(+d: Nat) -> {Lk.Bd(d) == Arr.C4.Nat.up(d, 4n) : Nat}:
  match d:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.double(z), Lk.Bd(p), Arr.C4.Nat.up(p, 4n), Bd4(p))

# x <= y gives a x <= a y
def MR(a: Nat, +x: Nat, +y: Nat, +h: {Nat.is_lt(x, 1n+y) == True{} : Bool}) -> {Nat.is_lt(Nat.mul(a, x), 1n+Nat.mul(a, y)) == True{} : Bool}:
  match a:
    case 0n:
      {==}
    case 1n+(+p):
      Nt.add.le(x, Nat.mul(p, x), y, Nat.mul(p, y), h, MR(p, x, y, h))

# 2^k R + r < 2^k W when r < 2^k and R < W
def PLT(+k: Nat, +R: Nat, +r: Nat, +W: Nat, +hr: {Nat.is_lt(r, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}, +hW: {Nat.is_lt(W, Nat.add(R, 1n)) == False{} : Bool})
    -> {Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, R), r), Arr.C4.Nat.up(k, W)) == True{} : Bool}:
  +l1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, R), r), Nat.add(Arr.C4.Nat.up(k, R), Arr.C4.Nat.up(k, 1n))), Nat.is_lt(r, Arr.C4.Nat.up(k, 1n)), True{}, Arr.V.Lt.sh(Arr.C4.Nat.up(k, R), r, Arr.C4.Nat.up(k, 1n)), hr)
  +l2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, R), r), Arr.C4.Nat.up(k, Nat.add(R, 1n))), Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, R), r), Nat.add(Arr.C4.Nat.up(k, R), Arr.C4.Nat.up(k, 1n))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, R), r), z), Arr.C4.Nat.up(k, Nat.add(R, 1n)), Nat.add(Arr.C4.Nat.up(k, R), Arr.C4.Nat.up(k, 1n)), Arr.V.Up.add(k, R, 1n)), l1)
  +l3 = Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(k, W), Arr.C4.Nat.up(k, Nat.add(R, 1n))), Nat.is_lt(W, Nat.add(R, 1n)), False{}, upLt(k, W, Nat.add(R, 1n)), hW)
  Nt.le.trans(1n+Nat.add(Arr.C4.Nat.up(k, R), r), Arr.C4.Nat.up(k, Nat.add(R, 1n)), Arr.C4.Nat.up(k, W), l2, Nt.nlt.le(Arr.C4.Nat.up(k, Nat.add(R, 1n)), Arr.C4.Nat.up(k, W), l3))

# 67 (X + 11) + 16 < 2^k W when X <= 2^k c, 67 c = m, 753 < 2^k and m < W
def FB(+k: Nat, +X: Nat, +c: Nat, +m: Nat, +W: Nat, +hX: {Nat.is_lt(X, 1n+Arr.C4.Nat.up(k, c)) == True{} : Bool}, +hm: {Nat.mul(67n, c) == m : Nat},
    +hr: {Nat.is_lt(753n, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}, +hW: {Nat.is_lt(W, Nat.add(m, 1n)) == False{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), Arr.C4.Nat.up(k, W)) == True{} : Bool}:
  +b1 = Nt.add.le.l(X, Arr.C4.Nat.up(k, c), 11n, hX)
  +b2 = MR(67n, Nat.add(X, 11n), Nat.add(Arr.C4.Nat.up(k, c), 11n), b1)
  +a1 = Nt.add.le.l(Nat.mul(67n, Nat.add(X, 11n)), Nat.mul(67n, Nat.add(Arr.C4.Nat.up(k, c), 11n)), 16n, b2)
  +e2 = Equal.trans(Nat, Nat.mul(67n, Arr.C4.Nat.up(k, c)), Arr.C4.Nat.up(k, Nat.mul(67n, c)), Arr.C4.Nat.up(k, m), Arr.V.Up.mul(k, 67n, c), Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(k, z), Nat.mul(67n, c), m, hm))
  +e1 = Equal.trans(Nat, Nat.mul(67n, Nat.add(Arr.C4.Nat.up(k, c), 11n)), Nat.add(Nat.mul(67n, Arr.C4.Nat.up(k, c)), Nat.mul(67n, 11n)), Nat.add(Arr.C4.Nat.up(k, m), 737n),
    Arr.V.Mul.add.r(67n, Arr.C4.Nat.up(k, c), 11n),
    Equal.trans(Nat, Nat.add(Nat.mul(67n, Arr.C4.Nat.up(k, c)), Nat.mul(67n, 11n)), Nat.add(Arr.C4.Nat.up(k, m), Nat.mul(67n, 11n)), Nat.add(Arr.C4.Nat.up(k, m), 737n),
      Equal.cong(Nat, Nat, z => Nat.add(z, Nat.mul(67n, 11n)), Nat.mul(67n, Arr.C4.Nat.up(k, c)), Arr.C4.Nat.up(k, m), e2),
      Equal.cong(Nat, Nat, z => Nat.add(Arr.C4.Nat.up(k, m), z), Nat.mul(67n, 11n), 737n, {==})))
  +E = Equal.trans(Nat, Nat.add(Nat.mul(67n, Nat.add(Arr.C4.Nat.up(k, c), 11n)), 16n), Nat.add(Nat.add(Arr.C4.Nat.up(k, m), 737n), 16n), Nat.add(Arr.C4.Nat.up(k, m), 753n),
    Equal.cong(Nat, Nat, z => Nat.add(z, 16n), Nat.mul(67n, Nat.add(Arr.C4.Nat.up(k, c), 11n)), Nat.add(Arr.C4.Nat.up(k, m), 737n), e1),
    Equal.trans(Nat, Nat.add(Nat.add(Arr.C4.Nat.up(k, m), 737n), 16n), Nat.add(Arr.C4.Nat.up(k, m), Nat.add(737n, 16n)), Nat.add(Arr.C4.Nat.up(k, m), 753n),
      Arr.C4.Nat.add_assoc(Arr.C4.Nat.up(k, m), 737n, 16n),
      Equal.cong(Nat, Nat, z => Nat.add(Arr.C4.Nat.up(k, m), z), Nat.add(737n, 16n), 753n, {==})))
  +a4 = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(Arr.C4.Nat.up(k, c), 11n)), 16n), Arr.C4.Nat.up(k, W)), Nat.is_lt(Nat.add(Arr.C4.Nat.up(k, m), 753n), Arr.C4.Nat.up(k, W)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(k, W)), Nat.add(Nat.mul(67n, Nat.add(Arr.C4.Nat.up(k, c), 11n)), 16n), Nat.add(Arr.C4.Nat.up(k, m), 753n), E),
    PLT(k, m, 753n, W, hr, hW))
  C2.lelt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), Nat.add(Nat.mul(67n, Nat.add(Arr.C4.Nat.up(k, c), 11n)), 16n), Arr.C4.Nat.up(k, W), a1, a4)

# Bd(23) = 2^16 512
def Bd23() -> {Lk.Bd(23n) == Arr.C4.Nat.up(16n, 512n) : Nat}:
  Equal.trans(Nat, Lk.Bd(23n), Arr.C4.Nat.up(23n, 4n), Arr.C4.Nat.up(16n, 512n), Bd4(23n),
    Equal.trans(Nat, Arr.C4.Nat.up(23n, 4n), Arr.C4.Nat.up(Nat.add(16n, 7n), 4n), Arr.C4.Nat.up(16n, 512n),
      Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 4n), 23n, Nat.add(16n, 7n), {==}),
      Equal.trans(Nat, Arr.C4.Nat.up(Nat.add(16n, 7n), 4n), Arr.C4.Nat.up(16n, Arr.C4.Nat.up(7n, 4n)), Arr.C4.Nat.up(16n, 512n),
        Equal.sym(Nat, Arr.C4.Nat.up(16n, Arr.C4.Nat.up(7n, 4n)), Arr.C4.Nat.up(Nat.add(16n, 7n), 4n), upa(16n, 7n, 4n)),
        Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(16n, z), Arr.C4.Nat.up(7n, 4n), 512n, {==}))))

# 67 (X + 11) + 16 < Bd(23) when X <= 2^16 c, 67 c = m < 512
def FB23(+X: Nat, +c: Nat, +m: Nat, +hX: {Nat.is_lt(X, 1n+Arr.C4.Nat.up(16n, c)) == True{} : Bool}, +hm: {Nat.mul(67n, c) == m : Nat}, +hW: {Nat.is_lt(512n, Nat.add(m, 1n)) == False{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), Lk.Bd(23n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), Lk.Bd(23n)), Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), Arr.C4.Nat.up(16n, 512n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), z), Lk.Bd(23n), Arr.C4.Nat.up(16n, 512n), Bd23()),
    FB(16n, X, c, m, 512n, hX, hm, {==}, hW))

# a < b and b <= c give a < c
def LTLE(+a: Nat, +b: Nat, +c: Nat, +h1: {Nat.is_lt(a, b) == True{} : Bool}, +h2: {Nat.is_lt(b, 1n+c) == True{} : Bool}) -> {Nat.is_lt(a, c) == True{} : Bool}:
  Nt.le.trans(1n+a, b, c, h1, h2)

# 2^24 < 67 to_nat(253952) (= 67 31 2^13); to_nat(253952) is only
# compared by is_lt (an evaluation), never by conversion (a deep walk)
def cP24() -> {Nat.is_lt(Arr.AR.P2(24n), Nat.mul(67n, U32.to_nat(253952))) == True{} : Bool}:
  +s2 = Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(24n), z), Nat.mul(67n, Arr.C4.Nat.up(13n, 31n)), Arr.C4.Nat.up(13n, 2077n),
    Equal.trans(Nat, Nat.mul(67n, Arr.C4.Nat.up(13n, 31n)), Arr.C4.Nat.up(13n, Nat.mul(67n, 31n)), Arr.C4.Nat.up(13n, 2077n), Arr.V.Up.mul(13n, 67n, 31n),
      Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(13n, z), Nat.mul(67n, 31n), 2077n, {==})))
  +s3 = Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(13n, 2077n)), Arr.AR.P2(24n), Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)),
    Equal.trans(Nat, Arr.AR.P2(24n), Arr.AR.P2(Nat.add(13n, 11n)), Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)), Equal.cong(Nat, Nat, z => Arr.AR.P2(z), 24n, Nat.add(13n, 11n), {==}), P2s(13n, 11n)))
  +s4 = Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)), Arr.C4.Nat.up(13n, 2077n)), Nat.is_lt(Arr.C4.Nat.up(11n, 1n), 2077n), True{}, upLt(13n, Arr.C4.Nat.up(11n, 1n), 2077n), {==})
  +lt = Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(24n), Nat.mul(67n, Arr.C4.Nat.up(13n, 31n))), Nat.is_lt(Arr.AR.P2(24n), Arr.C4.Nat.up(13n, 2077n)), True{}, s2,
    Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(24n), Arr.C4.Nat.up(13n, 2077n)), Nat.is_lt(Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)), Arr.C4.Nat.up(13n, 2077n)), True{}, s3, s4))
  +le = Nt.nlt.le(Arr.C4.Nat.up(13n, 31n), U32.to_nat(253952), {==})
  LTLE(Arr.AR.P2(24n), Nat.mul(67n, Arr.C4.Nat.up(13n, 31n)), Nat.mul(67n, U32.to_nat(253952)), lt, MR(67n, Arr.C4.Nat.up(13n, 31n), U32.to_nat(253952), le))
