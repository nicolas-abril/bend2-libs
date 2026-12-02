# Chunk wiring, part 1: DFPI's hK4 at dB = 13 (4 + ku < 2^15 for both
# speeds), the stored layer's hsg (stored_out grows 16 + hn(h) by at most
# 64 + 2 cov, from OUTG.sl at a maximal slack), the stored room hst from the
# run's budget hr, and the per-block hI / hX from zinv. See PROOF-PLAN.md
# (Wiring).
import Base
import ./spec.bend as Sp
import ./array.bend as Arr
import ./sink.bend as Sk
import ./link.bend as Lk
import ./lz77.bend as Lz
import ./lzt.bend as Tz
import ./lzp.bend as Lp
import ./lzs.bend as Z
import ./lzl.bend as Zl
import ./lzz.bend as Y
import ./writer.bend as Wr
import ./divmod.bend as DM
import ./chunks2.bend as C2
import ./lzr.bend as Lr
import ./l0loop.bend as L0l
import ./sbany.bend as SB
import ./dfsa.bend as TA
import ./dfsd.bend as Sd
import ./enbk.bend as Eb
import ./enloop.bend as El
import ./enstart.bend as Es
import ./dfh.bend as H
import ./dfi3.bend as Qd
import ./dfi4.bend as Df4
import ../deflate.bend as D

# Nat facts
# ---------

# Bd(e) is 2^(e+2), for a symbolic e
def bdp(+e: Nat) -> {Lk.Bd(e) == Arr.AR.P2(2n+e) : Nat}:
  {==}

# 3 < 4 P for P > 0
def lt3(P: Nat, h: {Nat.is_lt(0n, P) == True{} : Bool}) -> {Nat.is_lt(3n, Nat.double(Nat.double(P))) == True{} : Bool}:
  match P:
    case 0n:
      h
    case 1n+q:
      {==}

# x <= k + x
def le.sk(k: Nat, +x: Nat) -> {Nat.is_lt(x, 1n+Nat.add(k, x)) == True{} : Bool}:
  match k:
    case 0n:
      C2.le.refl(x)
    case 1n+(+q):
      Arr.V.Lt.succ(x, 1n+Nat.add(q, x), le.sk(q, x))

# T + a < T + b gives a < b
def canc(T: Nat, +a: Nat, +b: Nat, h: {Nat.is_lt(Nat.add(T, a), Nat.add(T, b)) == True{} : Bool}) -> {Nat.is_lt(a, b) == True{} : Bool}:
  match T:
    case 0n:
      h
    case 1n+(+q):
      canc(q, a, b, h)

# Kn < 2^(2+e) gives Kn + 3 < 2^(3+e)
def k3(+e: Nat, +Kn: Nat, +h: {Nat.is_lt(Kn, Arr.AR.P2(2n+e)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Kn, 3n), Arr.AR.P2(3n+e)) == True{} : Bool}:
  +a = C2.add.le.r(Kn, 3n, Arr.AR.P2(2n+e), Arr.V.Lt.succ(3n, Arr.AR.P2(2n+e), lt3(Arr.AR.P2(e), Arr.AR.p2.pos(e))))
  +a2 = C2.le.rwb(Nat.add(Kn, 3n), Nat.add(Kn, Arr.AR.P2(2n+e)), Nat.add(Arr.AR.P2(2n+e), Kn), Arr.C4.Nat.add_comm(Kn, Arr.AR.P2(2n+e)), a)
  Lz.le.lt(Nat.add(Kn, 3n), Nat.add(Arr.AR.P2(2n+e), Kn), Arr.AR.P2(3n+e), a2, Tz.add.p2(2n+e, 3n+e, {==}, Kn, h))

# 4 + ku < Bd(e) from the U32 compare ku + 4 < 2^(2+e) and ku < 2^(2+e)
def K4(+e: Nat, +he: {Nat.is_lt(3n+e, 32n) == True{} : Bool}, +ku: U32, +hKb: {Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(2n+e)) == True{} : Bool}, +hu: {U32.is_lt((ku + 4 : U32), Arr.AR.A.pow(2n+e)) == True{} : Bool}) -> {Nat.is_lt(4n+U32.to_nat(ku), Lk.Bd(e)) == True{} : Bool}:
  +Kn = U32.to_nat(ku)
  +e4 = Es.add4(3n+e, he, ku, Kn, {==}, k3(e, Kn, hKb))
  +hl = Df4.KB(2n+e, Lz.lt.pred(2n+e, 32n, he), (ku + 4 : U32), hu)
  +g1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Kn, 4n), Arr.AR.P2(2n+e)), Nat.is_lt(U32.to_nat((ku + 4 : U32)), Arr.AR.P2(2n+e)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.AR.P2(2n+e)), Nat.add(Kn, 4n), U32.to_nat((ku + 4 : U32)), Equal.sym(Nat, U32.to_nat((ku + 4 : U32)), Nat.add(Kn, 4n), e4)), hl)
  +g2 = Equal.trans(Bool, Nat.is_lt(Nat.add(4n, Kn), Arr.AR.P2(2n+e)), Nat.is_lt(Nat.add(Kn, 4n), Arr.AR.P2(2n+e)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Arr.AR.P2(2n+e)), Nat.add(4n, Kn), Nat.add(Kn, 4n), Arr.C4.Nat.add_comm(4n, Kn)), g1)
  Equal.trans(Bool, Nat.is_lt(4n+Kn, Lk.Bd(e)), Nat.is_lt(Nat.add(4n, Kn), Arr.AR.P2(2n+e)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(4n, Kn), x), Lk.Bd(e), Arr.AR.P2(2n+e), bdp(e)), g2)

# Exported: DFPI's hK4 at dB = 13 for a level's cap
def HK4(slow: Bool, +ku: U32, +heK: El.KE(slow, ku)) -> {Nat.is_lt(4n+U32.to_nat(ku), Lk.Bd(13n)) == True{} : Bool}:
  match slow:
    case True{}:
      K4(13n, {==}, ku, Equal.trans(Bool, Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(2n+13n)), Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Es.kE(True{}))), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(x)), 2n+13n, Es.kE(True{}), {==}), Df4.HKBS(True{}, ku, heK)), Equal.trans(Bool, U32.is_lt((ku + 4 : U32), Arr.AR.A.pow(15n)), U32.is_lt((32760 + 4 : U32), Arr.AR.A.pow(15n)), True{}, Equal.cong(U32, Bool, x => U32.is_lt((x + 4 : U32), Arr.AR.A.pow(15n)), ku, 32760, Equal.sym(U32, 32760, ku, heK)), {==}))
    case False{}:
      K4(13n, {==}, ku, Arr.BP.lt.trans(U32.to_nat(ku), Arr.AR.P2(1n+13n), Arr.AR.P2(2n+13n), Equal.trans(Bool, Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(1n+13n)), Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(Es.kE(False{}))), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(U32.to_nat(ku), Arr.AR.P2(x)), 1n+13n, Es.kE(False{}), {==}), Df4.HKBS(False{}, ku, heK)), Arr.AR.p2.lt(1n+13n, 2n+13n, {==})), Equal.trans(Bool, U32.is_lt((ku + 4 : U32), Arr.AR.A.pow(15n)), U32.is_lt((16383 + 4 : U32), Arr.AR.A.pow(15n)), True{}, Equal.cong(U32, Bool, x => U32.is_lt((x + 4 : U32), Arr.AR.A.pow(15n)), ku, 16383, Equal.sym(U32, 16383, ku, heK)), {==}))
