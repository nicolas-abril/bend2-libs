# Closed big-Nat bounds in 2^k units (see bign.bend): the output bound's
# per-chunk facts (hb5's cHc, room18's cR18) as generic lemmas over the
# big values, so only small Nats are compared; the big values meet their
# 2^k bounds by is_lt evaluations alone, never by conversion.
import Base
import ../../proof-kit/array.bend as Arr
import ./chunks2.bend as C2
import ./bign.bend as Bn
import ./topa.bend as Ta
import ./sharp0.bend as Sz
import ./lz77.bend as Lz
import ../../proof-kit/nat.bend as Nt

# a <= b gives 2^k a <= 2^k b
def upLe(+k: Nat, +a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Arr.C4.Nat.up(k, a), 1n+Arr.C4.Nat.up(k, b)) == True{} : Bool}:
  Nt.nlt.le(Arr.C4.Nat.up(k, a), Arr.C4.Nat.up(k, b), Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(k, b), Arr.C4.Nat.up(k, a)), Nat.is_lt(b, a), False{}, Nt.upLt(k, b, a), Nt.le.flip(a, b, h)))

# a <= b gives 2 a <= 2 b
def dblLe(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, 1n+b) == True{} : Bool}) -> {Nat.is_lt(Nat.double(a), 1n+Nat.double(b)) == True{} : Bool}:
  Nt.nlt.le(Nat.double(a), Nat.double(b), Equal.trans(Bool, Nat.is_lt(Nat.double(b), Nat.double(a)), Nat.is_lt(b, a), False{}, Arr.BP.dbl.lt(b, a), Nt.le.flip(a, b, h)))

# 2^k (2 a) = 2 (2^k a)
def updbl(+k: Nat, +a: Nat) -> {Arr.C4.Nat.up(k, Nat.double(a)) == Nat.double(Arr.C4.Nat.up(k, a)) : Nat}:
  match k:
    case 0n:
      {==}
    case 1n+(+q):
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(q, Nat.double(a)), Nat.double(Arr.C4.Nat.up(q, a)), updbl(q, a))

# hb5's per-chunk bound: (640 + X) + (8 X + X) <= 8 Y, from X <= 2^7 c,
# 640 + X <= 2^7 a, 2^4 d <= Y and a + 8 c + c <= d
def HCG(+X: Nat, +Y: Nat, +a: Nat, +c: Nat, +d: Nat,
    +hA: {Nat.is_lt(Nat.add(640n, X), 1n+Arr.C4.Nat.up(7n, a)) == True{} : Bool},
    +hX: {Nat.is_lt(X, 1n+Arr.C4.Nat.up(7n, c)) == True{} : Bool},
    +hY: {Nat.is_lt(Y, Arr.C4.Nat.up(4n, d)) == False{} : Bool},
    +hs: {Nat.is_lt(Nat.add(a, Nat.add(Ta.d8(c), c)), 1n+d) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(640n, X), Nat.add(Ta.d8(X), X)), 1n+Ta.d8(Y)) == True{} : Bool}:
  +U = Arr.C4.Nat.up(7n, c)
  +Z = Nat.add(a, Nat.add(Ta.d8(c), c))
  +m = Nt.add.le(Nat.add(640n, X), Nat.add(Ta.d8(X), X), Arr.C4.Nat.up(7n, a), Nat.add(Ta.d8(U), U), hA, Nt.add.le(Ta.d8(X), X, Ta.d8(U), U, Sz.D8U(X, U, hX), hX))
  +e = Equal.sym(Nat, Arr.C4.Nat.up(7n, Z), Nat.add(Arr.C4.Nat.up(7n, a), Nat.add(Ta.d8(U), U)),
    Equal.trans(Nat, Arr.C4.Nat.up(7n, Z), Nat.add(Arr.C4.Nat.up(7n, a), Arr.C4.Nat.up(7n, Nat.add(Ta.d8(c), c))), Nat.add(Arr.C4.Nat.up(7n, a), Nat.add(Arr.C4.Nat.up(7n, Ta.d8(c)), U)),
      Arr.V.Up.add(7n, a, Nat.add(Ta.d8(c), c)),
      Equal.cong(Nat, Nat, z => Nat.add(Arr.C4.Nat.up(7n, a), z), Arr.C4.Nat.up(7n, Nat.add(Ta.d8(c), c)), Nat.add(Arr.C4.Nat.up(7n, Ta.d8(c)), U), Arr.V.Up.add(7n, Ta.d8(c), c))))
  +l3 = upLe(7n, Z, d, hs)
  +l4 = Sz.D8U(Arr.C4.Nat.up(4n, d), Y, Nt.nlt.le(Arr.C4.Nat.up(4n, d), Y, hY))
  Nt.le.trans(Nat.add(Nat.add(640n, X), Nat.add(Ta.d8(X), X)), Arr.C4.Nat.up(7n, Z), Ta.d8(Y), Nt.le.rwb(Nat.add(Nat.add(640n, X), Nat.add(Ta.d8(X), X)), Nat.add(Arr.C4.Nat.up(7n, a), Nat.add(Ta.d8(U), U)), Arr.C4.Nat.up(7n, Z), e, m),
    Nt.le.trans(Arr.C4.Nat.up(7n, Z), Arr.C4.Nat.up(7n, d), Ta.d8(Y), l3, l4))

# room18's budget: ((80 + X) + ((4252 + P) + 2 X)) + (16 + H) < 2^k 256,
# from 80 + X <= 2^k 63, 4252 + P <= 2^k 66, X <= 2^k 62, 16 + H <= 2^k
def R18G(+k: Nat, +X: Nat, +P: Nat, +H: Nat,
    +h1: {Nat.is_lt(Nat.add(80n, X), 1n+Arr.C4.Nat.up(k, 63n)) == True{} : Bool},
    +h2: {Nat.is_lt(Nat.add(4252n, P), 1n+Arr.C4.Nat.up(k, 66n)) == True{} : Bool},
    +h3: {Nat.is_lt(X, 1n+Arr.C4.Nat.up(k, 62n)) == True{} : Bool},
    +h4: {Nat.is_lt(Nat.add(16n, H), 1n+Arr.C4.Nat.up(k, 1n)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(Nat.add(80n, X), Nat.add(Nat.add(4252n, P), Nat.double(X))), Nat.add(16n, H)), Arr.C4.Nat.up(k, Arr.C4.Nat.up(6n, 4n))) == True{} : Bool}:
  +S = Nat.add(Nat.add(Nat.add(80n, X), Nat.add(Nat.add(4252n, P), Nat.double(X))), Nat.add(16n, H))
  +U1 = Arr.C4.Nat.up(k, 63n)
  +U2 = Arr.C4.Nat.up(k, 66n)
  +U3 = Arr.C4.Nat.up(k, 62n)
  +U4 = Arr.C4.Nat.up(k, 1n)
  +T = Nat.add(Nat.add(U1, Nat.add(U2, Nat.double(U3))), U4)
  +m2 = Nt.add.le(Nat.add(4252n, P), Nat.double(X), U2, Nat.double(U3), h2, dblLe(X, U3, h3))
  +m1 = Nt.add.le(Nat.add(80n, X), Nat.add(Nat.add(4252n, P), Nat.double(X)), U1, Nat.add(U2, Nat.double(U3)), h1, m2)
  +m0 = Nt.add.le(Nat.add(Nat.add(80n, X), Nat.add(Nat.add(4252n, P), Nat.double(X))), Nat.add(16n, H), Nat.add(U1, Nat.add(U2, Nat.double(U3))), U4, m1, h4)
  +eA = Arr.V.Up.add(k, Nat.add(63n, Nat.add(66n, Nat.double(62n))), 1n)
  +eB = Arr.V.Up.add(k, 63n, Nat.add(66n, Nat.double(62n)))
  +eC = Arr.V.Up.add(k, 66n, Nat.double(62n))
  +eD = updbl(k, 62n)
  +e = Equal.sym(Nat, Arr.C4.Nat.up(k, Nat.add(Nat.add(63n, Nat.add(66n, Nat.double(62n))), 1n)), T,
    Equal.trans(Nat, Arr.C4.Nat.up(k, Nat.add(Nat.add(63n, Nat.add(66n, Nat.double(62n))), 1n)), Nat.add(Arr.C4.Nat.up(k, Nat.add(63n, Nat.add(66n, Nat.double(62n)))), U4), T, eA,
      Equal.trans(Nat, Nat.add(Arr.C4.Nat.up(k, Nat.add(63n, Nat.add(66n, Nat.double(62n)))), U4), Nat.add(Nat.add(U1, Arr.C4.Nat.up(k, Nat.add(66n, Nat.double(62n)))), U4), T,
        Equal.cong(Nat, Nat, z => Nat.add(z, U4), Arr.C4.Nat.up(k, Nat.add(63n, Nat.add(66n, Nat.double(62n)))), Nat.add(U1, Arr.C4.Nat.up(k, Nat.add(66n, Nat.double(62n)))), eB),
        Equal.trans(Nat, Nat.add(Nat.add(U1, Arr.C4.Nat.up(k, Nat.add(66n, Nat.double(62n)))), U4), Nat.add(Nat.add(U1, Nat.add(U2, Arr.C4.Nat.up(k, Nat.double(62n)))), U4), T,
          Equal.cong(Nat, Nat, z => Nat.add(Nat.add(U1, z), U4), Arr.C4.Nat.up(k, Nat.add(66n, Nat.double(62n))), Nat.add(U2, Arr.C4.Nat.up(k, Nat.double(62n))), eC),
          Equal.cong(Nat, Nat, z => Nat.add(Nat.add(U1, Nat.add(U2, z)), U4), Arr.C4.Nat.up(k, Nat.double(62n)), Nat.double(U3), eD)))))
  +le = Nt.le.rwb(S, T, Arr.C4.Nat.up(k, Nat.add(Nat.add(63n, Nat.add(66n, Nat.double(62n))), 1n)), e, m0)
  +lt = Equal.trans(Bool, Nat.is_lt(Arr.C4.Nat.up(k, Nat.add(Nat.add(63n, Nat.add(66n, Nat.double(62n))), 1n)), Arr.C4.Nat.up(k, Arr.C4.Nat.up(6n, 4n))), Nat.is_lt(Nat.add(Nat.add(63n, Nat.add(66n, Nat.double(62n))), 1n), Arr.C4.Nat.up(6n, 4n)), True{}, Nt.upLt(k, Nat.add(Nat.add(63n, Nat.add(66n, Nat.double(62n))), 1n), Arr.C4.Nat.up(6n, 4n)), {==})
  Nt.le.lt(S, Arr.C4.Nat.up(k, Nat.add(Nat.add(63n, Nat.add(66n, Nat.double(62n))), 1n)), Arr.C4.Nat.up(k, Arr.C4.Nat.up(6n, 4n)), le, lt)
