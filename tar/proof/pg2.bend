# tar cz's batches from the world (pg.bend), part 2: small facts. The
# carry's bytes (BCG), the depth-23 room (B23), a bound through a <= b
# (NLTM), the batch count below 2^13 and its step (KS, KINC), the parts'
# count from cdi4's (PN64), and 2^15 <= 2^19 (L32).
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/chunks2.bend as C2
import ../../deflate/proof/bign.bend as Bn
import ../../deflate/tar.bend as T
import ../../deflate/roundtrip.bend as R
import ../../byte-words/words.bend as Words
import ./fi.bend as I
import ./em.bend as EM
import ./cdi4.bend as I4
import ./pd2.bend as A

# the carry of bytes onto bytes is bytes
def BCG(n: Nat, h: List<&2, U32>, +acc: List<&2, U32>, +hb: {T.bytes_ok(h) == True{} : Bool}, +ha: {T.bytes_ok(acc) == True{} : Bool}) -> {T.bytes_ok(R.carry_go(n, h, acc)) == True{} : Bool}:
  match n, h:
    case 0n, h:
      ha
    case 1n+p, Nil{}:
      ha
    case 1n+p, Con{+x, +t}:
      BCG(p, t, Con{x, acc}, I.andr(U32.is_lt(x, 256), T.bytes_ok(t), hb), I.andI(U32.is_lt(x, 256), T.bytes_ok(acc), I.andl(U32.is_lt(x, 256), T.bytes_ok(t), hb), ha))

def ups(+p: Nat, +v: Nat) -> {Arr.C4.Nat.up(1n+p, v) == Nat.double(Arr.C4.Nat.up(p, v)) : Nat}:
  {==}

def bdu(+d: Nat) -> {Nat.double(Nat.double(Arr.AR.P2(d))) == Lk.Bd(d) : Nat}:
  {==}

# X <= 2^24 gives X + 16 < Bd(23)
def B23(+X: Nat, +hX: {Nat.is_lt(X, 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(X, 16n), Lk.Bd(23n)) == True{} : Bool}:
  +P = Arr.AR.P2(24n)
  +h1 = C2.add.le.l(X, P, 16n, hX)
  +h16 = I.ltL(Arr.AR.P2(4n), 16n, P, True{}, {==}, Arr.AR.p2.lt(4n, 24n, {==}))
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(P, 16n), Nat.add(P, P)), Nat.is_lt(16n, P), True{}, Arr.V.Lt.sh(P, 16n, P), h16)
  +e24 = Equal.trans(Nat, P, Arr.C4.Nat.up(24n, 1n), Nat.double(Arr.AR.P2(23n)), A.p2u(24n),
    Equal.trans(Nat, Arr.C4.Nat.up(24n, 1n), Nat.double(Arr.C4.Nat.up(23n, 1n)), Nat.double(Arr.AR.P2(23n)), ups(23n, 1n),
      Equal.cong(Nat, Nat, z => Nat.double(z), Arr.C4.Nat.up(23n, 1n), Arr.AR.P2(23n), Equal.sym(Nat, Arr.AR.P2(23n), Arr.C4.Nat.up(23n, 1n), A.p2u(23n)))))
  +e = Equal.trans(Nat, Nat.add(P, P), Nat.double(P), Lk.Bd(23n), Equal.sym(Nat, Nat.double(P), Nat.add(P, P), C2.dbl.add(P)),
    Equal.trans(Nat, Nat.double(P), Nat.double(Nat.double(Arr.AR.P2(23n))), Lk.Bd(23n), Equal.cong(Nat, Nat, z => Nat.double(z), P, Nat.double(Arr.AR.P2(23n)), e24), bdu(23n)))
  C2.lelt(Nat.add(X, 16n), Nat.add(P, 16n), Lk.Bd(23n), h1, I.ltR(Nat.add(P, 16n), Nat.add(P, P), Lk.Bd(23n), True{}, e, h2))

# Q < b fails, a <= b: Q < a fails
def NLTM(c: Bool, +Q: Nat, +a: Nat, +b: Nat, +ec: {Nat.is_lt(Q, a) == c : Bool}, +hab: {Nat.is_lt(a, 1n+b) == True{} : Bool}, +hQ: {Nat.is_lt(Q, b) == False{} : Bool}) -> {Nat.is_lt(Q, a) == False{} : Bool}:
  match c:
    case True{}:
      Arr.C1.Bool.clash.ft({Nat.is_lt(Q, a) == False{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(Q, b), True{}, Equal.sym(Bool, Nat.is_lt(Q, b), False{}, hQ), Bn.LTLE(Q, a, b, ec, hab)))
    case False{}:
      ec

# the batch count: k < KB < 2^13 as U32s
def KS(+k: U32, +KB: Nat, +hk: {Nat.is_lt(U32.to_nat(k), KB) == True{} : Bool}, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool}) -> {U32.is_lt(k, R.pow2(13n)) == True{} : Bool}:
  +h1 = Arr.BP.lt.trans(U32.to_nat(k), KB, Arr.AR.P2(13n), hk, hKB)
  +eP = Equal.trans(Nat, U32.to_nat(R.pow2(13n)), U32.to_nat(Arr.AR.A.pow(13n)), Arr.AR.P2(13n), Equal.cong(U32, Nat, u => U32.to_nat(u), R.pow2(13n), Arr.AR.A.pow(13n), {==}), Arr.AR.pow.val(13n, {==}))
  +h2 = I.ltR(U32.to_nat(k), Arr.AR.P2(13n), U32.to_nat(R.pow2(13n)), True{}, Equal.sym(Nat, U32.to_nat(R.pow2(13n)), Arr.AR.P2(13n), eP), h1)
  Equal.trans(Bool, U32.is_lt(k, R.pow2(13n)), Nat.is_lt(U32.to_nat(k), U32.to_nat(R.pow2(13n))), True{}, Equal.sym(Bool, Nat.is_lt(U32.to_nat(k), U32.to_nat(R.pow2(13n))), U32.is_lt(k, R.pow2(13n)), Lk.u.lt(k, R.pow2(13n))), h2)

# its step does not wrap
def KINC(+k: U32, +KB: Nat, +hk: {Nat.is_lt(U32.to_nat(k), KB) == True{} : Bool}, +hKB: {Nat.is_lt(KB, Arr.AR.P2(13n)) == True{} : Bool}) -> {U32.to_nat((k + 1 : U32)) == 1n+U32.to_nat(k) : Nat}:
  +x = U32.to_nat(k)
  +U = Arr.C4.Nat.up(32n, 1n)
  +h1 = Arr.BP.lt.trans(x, KB, Arr.AR.P2(13n), hk, hKB)
  +hs = C2.lelt(1n+x, Arr.AR.P2(13n), U, A.ltS(x, Arr.AR.P2(13n), h1), I.ltR(Arr.AR.P2(13n), Arr.AR.P2(32n), U, True{}, A.p2u(32n), Arr.AR.p2.lt(13n, 32n, {==})))
  +e = Equal.trans(Nat, 1n+x, Nat.add(x, 1n), Nat.add(x, U32.to_nat(1)), Equal.sym(Nat, Nat.add(x, 1n), 1n+x, Arr.BP.add.one(x)), Equal.cong(Nat, Nat, z => Nat.add(x, z), 1n, U32.to_nat(1), {==}))
  +hb = I.ltL(1n+x, Nat.add(x, U32.to_nat(1)), U, True{}, e, hs)
  Equal.trans(Nat, U32.to_nat((k + 1 : U32)), Nat.add(x, U32.to_nat(1)), 1n+x, Arr.BP.U.add(k, 1, hb), Equal.sym(Nat, 1n+x, Nat.add(x, U32.to_nat(1)), e))

# 4096 < 2^13
def K13() -> {Nat.is_lt(4096n, Arr.AR.P2(13n)) == True{} : Bool}:
  I.ltL(Arr.AR.P2(12n), 4096n, Arr.AR.P2(13n), True{}, {==}, Arr.AR.p2.lt(12n, 13n, {==}))

# 32768 <= 2^19
def L32() -> {Nat.is_lt(32768n, 1n+Arr.AR.P2(19n)) == True{} : Bool}:
  C2.nlt.le(32768n, Arr.AR.P2(19n), {==})


# the parts' count: em's plen below K as cdi4's is
def PNk(t: List<&1, Words.Sink>, K: Nat, +hp: {Nat.is_lt(I4.plen(t), K) == True{} : Bool}) -> {Nat.is_lt(EM.plen(t), K) == True{} : Bool}:
  match t, K:
    case Nil{}, K:
      hp
    case Con{h, r}, 0n:
      Arr.C1.Bool.clash.ft({Nat.is_lt(EM.plen(Con{h, r}), 0n) == True{} : Bool}, Equal.trans(Bool, False{}, Nat.is_lt(I4.plen(Con{h, r}), 0n), True{}, Equal.sym(Bool, Nat.is_lt(I4.plen(Con{h, r}), 0n), False{}, Arr.V.Lt.no0(I4.plen(Con{h, r}))), hp))
    case Con{h, r}, 1n+k:
      PNk(r, k, hp)

def PN64(ps: List<&1, Words.Sink>, +hp: {Nat.is_lt(I4.plen(ps), 64n) == True{} : Bool}) -> {Nat.is_lt(EM.pn(ps), 64n) == True{} : Bool}:
  match ps:
    case Nil{}:
      {==}
    case Con{h, t}:
      PNk(t, 63n, hp)
