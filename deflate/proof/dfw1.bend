# Chunk wiring, part 1: DFPI's hK4 at dB = 13 (4 + ku < 2^15 for both
# speeds), the stored layer's hsg (stored_out grows 16 + hn(h) by at most
# 64 + 2 cov, from OUTG.sl at a maximal slack), the stored room hst from the
# run's budget hr, and the per-block hI / hX from zinv. See PROOF-PLAN.md
# (Wiring).
import Base
import ./spec.bend as Sp
import ../../proof-kit/array.bend as Arr
import ./sink.bend as Sk
import ../../proof-kit/lists.bend as Lk
import ./lz77.bend as Lz
import ./lzt.bend as Tz
import ./lzp.bend as Lp
import ./lzs.bend as Z
import ./lzl.bend as Zl
import ./lzz.bend as Y
import ./writer.bend as Wr
import ../../proof-kit/divmod.bend as DM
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
import ../../proof-kit/nat.bend as Nt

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
      Nt.le.refl(x)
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
  +a = Nt.add.le.r(Kn, 3n, Arr.AR.P2(2n+e), Arr.V.Lt.succ(3n, Arr.AR.P2(2n+e), lt3(Arr.AR.P2(e), Arr.AR.p2.pos(e))))
  +a2 = Nt.le.rwb(Nat.add(Kn, 3n), Nat.add(Kn, Arr.AR.P2(2n+e)), Nat.add(Arr.AR.P2(2n+e), Kn), Arr.C4.Nat.add_comm(Kn, Arr.AR.P2(2n+e)), a)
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

# The stored layer's hsg
# ----------------------

# 20 (cov / 65535) <= cov
def m20(+cov: U32) -> {Nat.is_lt(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), 1n+U32.to_nat(cov)) == True{} : Bool}:
  +q = U32.to_nat((cov / 65535 : U32))
  +eD = L0l.OUT.d(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), U32.to_nat(65535), {==})
  Nt.le.trans(Nat.mul(q, 20n), Nat.mul(q, U32.to_nat(65535)), U32.to_nat(cov), Sk.nlt.le(Nat.mul(q, 20n), Nat.mul(q, U32.to_nat(65535)), L0l.mulmono(q, U32.to_nat(65535), {==})), Sk.nlt.le(Nat.mul(q, U32.to_nat(65535)), U32.to_nat(cov), L0l.jle(Nat.mul(q, U32.to_nat(65535)), U32.to_nat((cov % 65535 : U32)), U32.to_nat(cov), eD)))

# the stored room's shape with slack Tq is Tq + its shape without
def shp(+Cn: Nat, +M: Nat, +Tq: Nat, +Hh: Nat) -> {Nat.add(Nat.add(36n, Nat.add(Cn, Nat.add(M, Tq))), Hh) == Nat.add(Tq, Nat.add(Nat.add(36n, Nat.add(Cn, M)), Hh)) : Nat}:
  +e2 = Equal.trans(Nat, Nat.add(Cn, Nat.add(M, Tq)), Nat.add(Cn, Nat.add(Tq, M)), Nat.add(Tq, Nat.add(Cn, M)), Equal.cong(Nat, Nat, x => Nat.add(Cn, x), Nat.add(M, Tq), Nat.add(Tq, M), Arr.C4.Nat.add_comm(M, Tq)), L0l.add.sk(Tq, Cn, M))
  +e3 = Equal.trans(Nat, Nat.add(36n, Nat.add(Cn, Nat.add(M, Tq))), Nat.add(36n, Nat.add(Tq, Nat.add(Cn, M))), Nat.add(Tq, Nat.add(36n, Nat.add(Cn, M))), Equal.cong(Nat, Nat, x => Nat.add(36n, x), Nat.add(Cn, Nat.add(M, Tq)), Nat.add(Tq, Nat.add(Cn, M)), e2), L0l.add.sk(Tq, 36n, Nat.add(Cn, M)))
  Equal.trans(Nat, Nat.add(Nat.add(36n, Nat.add(Cn, Nat.add(M, Tq))), Hh), Nat.add(Nat.add(Tq, Nat.add(36n, Nat.add(Cn, M))), Hh), Nat.add(Tq, Nat.add(Nat.add(36n, Nat.add(Cn, M)), Hh)), Equal.cong(Nat, Nat, x => Nat.add(x, Hh), Nat.add(36n, Nat.add(Cn, Nat.add(M, Tq))), Nat.add(Tq, Nat.add(36n, Nat.add(Cn, M))), e3), Arr.C4.Nat.add_assoc(Tq, Nat.add(36n, Nat.add(Cn, M)), Hh))

# the room at the maximal slack Tq = Bv - 1 - Yv
def SLK2(+Cn: Nat, +M: Nat, +Hh: Nat, +Bv: Nat, +hY: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Cn, M)), Hh), Bv) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Cn, Nat.add(M, Nat.sub(Bv, 1n+Nat.add(Nat.add(36n, Nat.add(Cn, M)), Hh))))), Hh), Bv) == True{} : Bool}:
  +Yv = Nat.add(Nat.add(36n, Nat.add(Cn, M)), Hh)
  +Tq = Nat.sub(Bv, 1n+Yv)
  +eB = Lr.addsub(1n+Yv, Bv, hY)
  +h1 = Equal.trans(Bool, Nat.is_lt(Nat.add(Yv, Tq), Bv), Nat.is_lt(Nat.add(Yv, Tq), 1n+Nat.add(Yv, Tq)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(Yv, Tq), x), Bv, 1n+Nat.add(Yv, Tq), Equal.sym(Nat, Nat.add(1n+Yv, Tq), Bv, eB)), Nt.le.refl(Nat.add(Yv, Tq)))
  +h2 = Equal.trans(Bool, Nat.is_lt(Nat.add(Tq, Yv), Bv), Nat.is_lt(Nat.add(Yv, Tq), Bv), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Bv), Nat.add(Tq, Yv), Nat.add(Yv, Tq), Arr.C4.Nat.add_comm(Tq, Yv)), h1)
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Cn, Nat.add(M, Tq))), Hh), Bv), Nat.is_lt(Nat.add(Tq, Yv), Bv), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Bv), Nat.add(Nat.add(36n, Nat.add(Cn, Nat.add(M, Tq))), Hh), Nat.add(Tq, Yv), shp(Cn, M, Tq, Hh)), h2)

# Tq + X < Bv at that slack gives X <= Yv
def SGc(+Yv: Nat, +Bv: Nat, +hY: {Nat.is_lt(Yv, Bv) == True{} : Bool}, +X: Nat, +r: {Nat.is_lt(Nat.add(Nat.sub(Bv, 1n+Yv), X), Bv) == True{} : Bool}) -> {Nat.is_lt(X, 1n+Yv) == True{} : Bool}:
  +Tq = Nat.sub(Bv, 1n+Yv)
  +eB = Equal.trans(Nat, Bv, Nat.add(1n+Yv, Tq), Nat.add(Tq, 1n+Yv), Equal.sym(Nat, Nat.add(1n+Yv, Tq), Bv, Lr.addsub(1n+Yv, Bv, hY)), Arr.C4.Nat.add_comm(1n+Yv, Tq))
  canc(Tq, X, 1n+Yv, Equal.trans(Bool, Nat.is_lt(Nat.add(Tq, X), Nat.add(Tq, 1n+Yv)), Nat.is_lt(Nat.add(Tq, X), Bv), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(Tq, X), x), Nat.add(Tq, 1n+Yv), Bv, Equal.sym(Nat, Bv, Nat.add(Tq, 1n+Yv), eB)), r))

# 36 + (C + M) + H <= (64 + 2 C) + (16 + H) for M <= C
def SGY(+Cn: Nat, +M: Nat, +Hh: Nat, +hM: {Nat.is_lt(M, 1n+Cn) == True{} : Bool}) -> {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Cn, M)), Hh), 1n+Nat.add(Nat.add(64n, Nat.double(Cn)), Nat.add(16n, Hh))) == True{} : Bool}:
  +b1 = Nt.le.rwb(Nat.add(Cn, M), Nat.add(Cn, Cn), Nat.double(Cn), Equal.sym(Nat, Nat.double(Cn), Nat.add(Cn, Cn), Arr.V.Dbl.add(Cn)), Nt.add.le.r(Cn, M, Cn, hM))
  +b2 = Nt.add.le(36n, Nat.add(Cn, M), 64n, Nat.double(Cn), {==}, b1)
  Nt.add.le(Nat.add(36n, Nat.add(Cn, M)), Hh, Nat.add(64n, Nat.double(Cn)), Nat.add(16n, Hh), b2, le.sk(16n, Hh))

# Exported: QB's hsg for the stored writer on the chunk tree (dfsd's
# BLK / WR parameters, the stored room hs0 at T = 0)
def hsg(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +t: Arr.D.BT, +ks: List<&2, Lp.TkM>, +B: Nat, +iend: U32, +hI: {U32.to_nat(iend) == Z.kend(B, ks) : Nat}, +hX: {Nat.is_lt(Z.kend(B, ks), Lk.Bd(d)) == True{} : Bool}, +fl: Bool, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool},
    +hs0: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(Z.mcov(ks)), Nat.add(Nat.mul(U32.to_nat((Z.mcov(ks) / 65535 : U32)), 20n), 0n))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(SB.aloopS(1n+U32.to_nat((Z.mcov(ks) / 65535 : U32)), d0, a, 0, (iend - Z.mcov(ks) : U32), Z.mcov(ks), (Z.mcov(ks) / 65535 + 1 : U32), fl, TA.TLd(d, t))))), 1n+Nat.add(Qd.SCf(ks), Nat.add(16n, Sk.hn(Wr.aw.h(a))))) == True{} : Bool}:
  +Cn = U32.to_nat(Z.mcov(ks))
  +M = Nat.mul(U32.to_nat((Z.mcov(ks) / 65535 : U32)), 20n)
  +Hh = Sk.hn(Wr.aw.h(a))
  +Yv = Nat.add(Nat.add(36n, Nat.add(Cn, M)), Hh)
  +hY = Equal.trans(Bool, Nat.is_lt(Yv, Lk.Bd(dm)), Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Cn, Nat.add(M, 0n))), Hh), Lk.Bd(dm)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Cn, x)), Hh), Lk.Bd(dm)), M, Nat.add(M, 0n), Equal.sym(Nat, Nat.add(M, 0n), M, Arr.C4.Nat.add_zero(M))), hs0)
  +r = SB.OUTG.sl(U32.to_nat(65535), {==}, L0l.c.pos65(), Z.mcov(ks), d, h2, Sd.hNd(ks, B, d, h2, hX), (iend - Z.mcov(ks) : U32), B, Sd.hS(ks, B, d, h2, iend, hI, hX), Sd.hSN(ks, B, d, h2, hX), d0, a, dm, hw, hdm30, Nat.sub(Lk.Bd(dm), 1n+Yv), SLK2(Cn, M, Hh, Lk.Bd(dm), hY), fl, TA.TLd(d, t))
  Lz.le.lt(Nat.add(16n, Sk.hn(Wr.aw.h(SB.aloopS(1n+U32.to_nat((Z.mcov(ks) / 65535 : U32)), d0, a, 0, (iend - Z.mcov(ks) : U32), Z.mcov(ks), (Z.mcov(ks) / 65535 + 1 : U32), fl, TA.TLd(d, t))))), Yv, 1n+Nat.add(Qd.SCf(ks), Nat.add(16n, Hh)),
    SGc(Yv, Lk.Bd(dm), hY, Nat.add(16n, Sk.hn(Wr.aw.h(SB.aloopS(1n+U32.to_nat((Z.mcov(ks) / 65535 : U32)), d0, a, 0, (iend - Z.mcov(ks) : U32), Z.mcov(ks), (Z.mcov(ks) / 65535 + 1 : U32), fl, TA.TLd(d, t))))), r),
    SGY(Cn, M, Hh, m20(Z.mcov(ks))))

# Exported: QB's hsx, the stored writer's sharp bound 16 + hn(aso) <= 36 + C
# + 20 (C / 65535) + hn(a) (dfsd's BLK / WR parameters, the stored room at T = 0)
def hsx(+d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +t: Arr.D.BT, +ks: List<&2, Lp.TkM>, +B: Nat, +iend: U32, +hI: {U32.to_nat(iend) == Z.kend(B, ks) : Nat}, +hX: {Nat.is_lt(Z.kend(B, ks), Lk.Bd(d)) == True{} : Bool}, +fl: Bool, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool},
    +hs0: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(Z.mcov(ks)), Nat.add(Nat.mul(U32.to_nat((Z.mcov(ks) / 65535 : U32)), 20n), 0n))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(SB.aloopS(1n+U32.to_nat((Z.mcov(ks) / 65535 : U32)), d0, a, 0, (iend - Z.mcov(ks) : U32), Z.mcov(ks), (Z.mcov(ks) / 65535 + 1 : U32), fl, TA.TLd(d, t))))), 1n+Nat.add(Nat.add(36n, Nat.add(U32.to_nat(Z.mcov(ks)), Nat.mul(U32.to_nat((Z.mcov(ks) / 65535 : U32)), 20n))), Sk.hn(Wr.aw.h(a)))) == True{} : Bool}:
  +Cn = U32.to_nat(Z.mcov(ks))
  +M = Nat.mul(U32.to_nat((Z.mcov(ks) / 65535 : U32)), 20n)
  +Hh = Sk.hn(Wr.aw.h(a))
  +Yv = Nat.add(Nat.add(36n, Nat.add(Cn, M)), Hh)
  +hY = Equal.trans(Bool, Nat.is_lt(Yv, Lk.Bd(dm)), Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Cn, Nat.add(M, 0n))), Hh), Lk.Bd(dm)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Cn, x)), Hh), Lk.Bd(dm)), M, Nat.add(M, 0n), Equal.sym(Nat, Nat.add(M, 0n), M, Arr.C4.Nat.add_zero(M))), hs0)
  +r = SB.OUTG.sl(U32.to_nat(65535), {==}, L0l.c.pos65(), Z.mcov(ks), d, h2, Sd.hNd(ks, B, d, h2, hX), (iend - Z.mcov(ks) : U32), B, Sd.hS(ks, B, d, h2, iend, hI, hX), Sd.hSN(ks, B, d, h2, hX), d0, a, dm, hw, hdm30, Nat.sub(Lk.Bd(dm), 1n+Yv), SLK2(Cn, M, Hh, Lk.Bd(dm), hY), fl, TA.TLd(d, t))
  SGc(Yv, Lk.Bd(dm), hY, Nat.add(16n, Sk.hn(Wr.aw.h(SB.aloopS(1n+U32.to_nat((Z.mcov(ks) / 65535 : U32)), d0, a, 0, (iend - Z.mcov(ks) : U32), Z.mcov(ks), (Z.mcov(ks) / 65535 + 1 : U32), fl, TA.TLd(d, t))))), r)

# Exported: the stored room hs0 (dfsd's WR at T = 0) from the run's budget
# at an emitting round (hsum's form of rm(rc ..))
def HST(+P1: Nat, +P2: Nat, +R1: Nat, +Tt: Nat, +RS: Nat, +Cn: Nat, +M: Nat, +hM: {Nat.is_lt(M, 1n+Cn) == True{} : Bool}, +Hh: Nat, +Bv: Nat,
    +h: {Nat.is_lt(Qd.hsum(P1, P2, R1, Tt, Nat.add(Nat.add(64n, Nat.double(Cn)), RS), Nat.add(16n, Hh)), Bv) == True{} : Bool})
    -> {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Cn, Nat.add(M, 0n))), Hh), Bv) == True{} : Bool}:
  +Y0 = Nat.add(36n, Nat.add(Cn, Nat.add(M, 0n)))
  +hM0 = Equal.trans(Bool, Nat.is_lt(Nat.add(M, 0n), 1n+Cn), Nat.is_lt(M, 1n+Cn), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, 1n+Cn), Nat.add(M, 0n), M, Arr.C4.Nat.add_zero(M)), hM)
  +b1 = Nt.le.rwb(Nat.add(Cn, Nat.add(M, 0n)), Nat.add(Cn, Cn), Nat.double(Cn), Equal.sym(Nat, Nat.double(Cn), Nat.add(Cn, Cn), Arr.V.Dbl.add(Cn)), Nt.add.le.r(Cn, Nat.add(M, 0n), Cn, hM0))
  +b2 = Nt.add.le(36n, Nat.add(Cn, Nat.add(M, 0n)), 68n, Nat.double(Cn), {==}, b1)
  +c1 = Nt.le.trans(Y0, Nat.add(68n, Nat.double(Cn)), (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS)), b2, Lz.le.add(Nat.add(68n, Nat.double(Cn)), RS))
  +c2 = Nt.le.trans(Y0, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS)), Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS))), c1, le.sk(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS))))
  +c3 = Nt.le.trans(Y0, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS))), Nat.add(R1, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS)))), c2, le.sk(R1, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS)))))
  +c4 = Nt.le.trans(Y0, Nat.add(R1, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS)))), Nat.add(P2, Nat.add(R1, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS))))), c3, le.sk(P2, Nat.add(R1, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS))))))
  +c5 = Nt.le.trans(Y0, Nat.add(P2, Nat.add(R1, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS))))), Nat.add(P1, Nat.add(P2, Nat.add(R1, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS)))))), c4, le.sk(P1, Nat.add(P2, Nat.add(R1, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS)))))))
  +f = Nt.add.le(Y0, Hh, Nat.add(P1, Nat.add(P2, Nat.add(R1, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS)))))), Nat.add(16n, Hh), c5, le.sk(16n, Hh))
  Lz.le.lt(Nat.add(Y0, Hh), Nat.add(Nat.add(P1, Nat.add(P2, Nat.add(R1, Nat.add(Tt, (4n+Nat.add(Nat.add(64n, Nat.double(Cn)), RS)))))), Nat.add(16n, Hh)), Bv, f, h)

# Per-block positions from zinv
# ----------------------------

# zinv's position is at most N
def ZLN(z: Zl.MZ, +d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +Kz: Nat, +hz: {Y.zinv(d, t, B, N, Kz, z) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(Y.zi(z)), 1n+N) == True{} : Bool}:
  match z:
    case Zl.MZ{+tb, s, +i, +ml, rc, bg, done, +stop}:
      match s:
        case Z.TS{+ks, +ob, mk}:
          +c8 = Bool.or(stop, Bool.and(Nat.is_lt(U32.to_nat(i), N), Nat.is_lt(U32.to_nat(Z.mnt(ks)), Kz)))
          +c7 = Bool.and(Y.mlok(ml), c8)
          +c6 = Bool.and(Nat.is_lt(U32.to_nat(i), 1n+N), c7)
          +c5 = Bool.and(Arr.AR.perf(4n, ob), c6)
          +c4 = Bool.and(Lp.mperf(tb), c5)
          +c3 = Bool.and(Tz.tle2(U32.to_nat(i), tb), c4)
          +c2 = Bool.and(Z.kv(d, t, B, ks), c3)
          Arr.BP.and.l(Nat.is_lt(U32.to_nat(i), 1n+N), c7, Arr.BP.and.r(Arr.AR.perf(4n, ob), c6, Arr.BP.and.r(Lp.mperf(tb), c5, Arr.BP.and.r(Tz.tle2(U32.to_nat(i), tb), c4, Arr.BP.and.r(Z.kv(d, t, B, ks), c3, Arr.BP.and.r(Nat.is_eq(U32.to_nat(i), Z.kend(B, ks)), c2, hz))))))

# Exported: PBS's hI (the block ends at the pass's position)
def QI(+z1: Zl.MZ, +n: U32, +d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +Kz: Nat, +hz1: {Y.zinv(d, t, B, N, Kz, z1) == True{} : Bool}) -> {U32.to_nat(Y.zi(z1)) == Z.kend(B, H.tks(Eb.zs(z1, n))) : Nat}:
  Equal.sym(Nat, Z.kend(B, H.tks(Eb.zs(z1, n))), U32.to_nat(Y.zi(z1)), Equal.trans(Nat, Z.kend(B, H.tks(Eb.zs(z1, n))), Z.kend(B, Eb.zks(z1)), U32.to_nat(Y.zi(z1)), Equal.cong(List<&2, Lp.TkM>, Nat, x => Z.kend(B, x), H.tks(Eb.zs(z1, n)), Eb.zks(z1), H.ZSK(z1, n)), El.ZKE(z1, d, t, B, N, Kz, hz1)))

# Exported: PBS's hX (the block ends inside the tree, N < Bd(d))
def QX(+z1: Zl.MZ, +n: U32, +d: Nat, +t: Arr.D.BT, +B: Nat, +N: Nat, +Kz: Nat, +hz1: {Y.zinv(d, t, B, N, Kz, z1) == True{} : Bool}, +hNd: {Nat.is_lt(N, Lk.Bd(d)) == True{} : Bool}) -> {Nat.is_lt(Z.kend(B, H.tks(Eb.zs(z1, n))), Lk.Bd(d)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Z.kend(B, H.tks(Eb.zs(z1, n))), Lk.Bd(d)), Nat.is_lt(U32.to_nat(Y.zi(z1)), Lk.Bd(d)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(x, Lk.Bd(d)), Z.kend(B, H.tks(Eb.zs(z1, n))), U32.to_nat(Y.zi(z1)), Equal.sym(Nat, U32.to_nat(Y.zi(z1)), Z.kend(B, H.tks(Eb.zs(z1, n))), QI(z1, n, d, t, B, N, Kz, hz1))), Lz.le.lt(U32.to_nat(Y.zi(z1)), N, Lk.Bd(d), ZLN(z1, d, t, B, N, Kz, hz1), hNd))
