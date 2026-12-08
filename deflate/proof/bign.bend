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

# 2^(a + b) = 2^a 2^b
def P2s(+a: Nat, +b: Nat) -> {Arr.AR.P2(Nat.add(a, b)) == Arr.C4.Nat.up(a, Arr.C4.Nat.up(b, 1n)) : Nat}:
  Equal.sym(Nat, Arr.C4.Nat.up(a, Arr.C4.Nat.up(b, 1n)), Arr.C4.Nat.up(Nat.add(a, b), 1n), Nt.upa(a, b, 1n))

# 67 (X + 11) + 16 < 2^k W when X <= 2^k c, 67 c = m, 753 < 2^k and m < W
def FB(+k: Nat, +X: Nat, +c: Nat, +m: Nat, +W: Nat, +hX: {Nat.is_lt(X, 1n+Arr.C4.Nat.up(k, c)) == True{} : Bool}, +hm: {Nat.mul(67n, c) == m : Nat},
    +hr: {Nat.is_lt(753n, Arr.C4.Nat.up(k, 1n)) == True{} : Bool}, +hW: {Nat.is_lt(W, Nat.add(m, 1n)) == False{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), Arr.C4.Nat.up(k, W)) == True{} : Bool}:
  +b1 = Nt.add.le.l(X, Arr.C4.Nat.up(k, c), 11n, hX)
  +b2 = Nt.MR(67n, Nat.add(X, 11n), Nat.add(Arr.C4.Nat.up(k, c), 11n), b1)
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
    Nt.PLT(k, m, 753n, W, hr, hW))
  Nt.lelt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), Nat.add(Nat.mul(67n, Nat.add(Arr.C4.Nat.up(k, c), 11n)), 16n), Arr.C4.Nat.up(k, W), a1, a4)

# Bd(23) = 2^16 512
def Bd23() -> {Lk.Bd(23n) == Arr.C4.Nat.up(16n, 512n) : Nat}:
  Equal.trans(Nat, Lk.Bd(23n), Arr.C4.Nat.up(23n, 4n), Arr.C4.Nat.up(16n, 512n), Lk.Bd4(23n),
    Equal.trans(Nat, Arr.C4.Nat.up(23n, 4n), Arr.C4.Nat.up(Nat.add(16n, 7n), 4n), Arr.C4.Nat.up(16n, 512n),
      Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(z, 4n), 23n, Nat.add(16n, 7n), {==}),
      Equal.trans(Nat, Arr.C4.Nat.up(Nat.add(16n, 7n), 4n), Arr.C4.Nat.up(16n, Arr.C4.Nat.up(7n, 4n)), Arr.C4.Nat.up(16n, 512n),
        Equal.sym(Nat, Arr.C4.Nat.up(16n, Arr.C4.Nat.up(7n, 4n)), Arr.C4.Nat.up(Nat.add(16n, 7n), 4n), Nt.upa(16n, 7n, 4n)),
        Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(16n, z), Arr.C4.Nat.up(7n, 4n), 512n, {==}))))

# 67 (X + 11) + 16 < Bd(23) when X <= 2^16 c, 67 c = m < 512
def FB23(+X: Nat, +c: Nat, +m: Nat, +hX: {Nat.is_lt(X, 1n+Arr.C4.Nat.up(16n, c)) == True{} : Bool}, +hm: {Nat.mul(67n, c) == m : Nat}, +hW: {Nat.is_lt(512n, Nat.add(m, 1n)) == False{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), Lk.Bd(23n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), Lk.Bd(23n)), Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), Arr.C4.Nat.up(16n, 512n)), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.mul(67n, Nat.add(X, 11n)), 16n), z), Lk.Bd(23n), Arr.C4.Nat.up(16n, 512n), Bd23()),
    FB(16n, X, c, m, 512n, hX, hm, {==}, hW))

# 2^24 < 67 to_nat(253952) (= 67 31 2^13); to_nat(253952) is only
# compared by is_lt (an evaluation), never by conversion (a deep walk)
def cP24() -> {Nat.is_lt(Arr.AR.P2(24n), Nat.mul(67n, U32.to_nat(253952))) == True{} : Bool}:
  +s2 = Equal.cong(Nat, Bool, z => Nat.is_lt(Arr.AR.P2(24n), z), Nat.mul(67n, Arr.C4.Nat.up(13n, 31n)), Arr.C4.Nat.up(13n, 2077n),
    Equal.trans(Nat, Nat.mul(67n, Arr.C4.Nat.up(13n, 31n)), Arr.C4.Nat.up(13n, Nat.mul(67n, 31n)), Arr.C4.Nat.up(13n, 2077n), Arr.V.Up.mul(13n, 67n, 31n),
      Equal.cong(Nat, Nat, z => Arr.C4.Nat.up(13n, z), Nat.mul(67n, 31n), 2077n, {==})))
  +s3 = Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(13n, 2077n)), Arr.AR.P2(24n), Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)),
    Equal.trans(Nat, Arr.AR.P2(24n), Arr.AR.P2(Nat.add(13n, 11n)), Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)), Equal.cong(Nat, Nat, z => Arr.AR.P2(z), 24n, Nat.add(13n, 11n), {==}), P2s(13n, 11n)))
  +s4 = Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)), Arr.C4.Nat.up(13n, 2077n)), Nat.is_lt(Arr.C4.Nat.up(11n, 1n), 2077n), True{}, Nt.upLt(13n, Arr.C4.Nat.up(11n, 1n), 2077n), {==})
  +lt = Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(24n), Nat.mul(67n, Arr.C4.Nat.up(13n, 31n))), Nat.is_lt(Arr.AR.P2(24n), Arr.C4.Nat.up(13n, 2077n)), True{}, s2,
    Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(24n), Arr.C4.Nat.up(13n, 2077n)), Nat.is_lt(Arr.C4.Nat.up(13n, Arr.C4.Nat.up(11n, 1n)), Arr.C4.Nat.up(13n, 2077n)), True{}, s3, s4))
  +le = Nt.nlt.le(Arr.C4.Nat.up(13n, 31n), U32.to_nat(253952), {==})
  Nt.LTLE(Arr.AR.P2(24n), Nat.mul(67n, Arr.C4.Nat.up(13n, 31n)), Nat.mul(67n, U32.to_nat(253952)), lt, Nt.MR(67n, Arr.C4.Nat.up(13n, 31n), U32.to_nat(253952), le))
