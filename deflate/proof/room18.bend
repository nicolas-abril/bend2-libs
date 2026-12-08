# Room at 18, part 3 (PROOF-PLAN.md, "Room at 18"): every chunk's room
# budget HRK (dfw4.bend; DFPI's hr at the chunk's first state) holds at
# writer depth dm = 18: rc = 20 F0 + KR(kE) + 2 (N - B0) with the fuel
# F0 = (N - B0) / 256 + 4 (so 20 F0 <= 80 + (N - B0)), N - B0 <= 253952 and
# KR(kE) <= 4252 + 2^18: about 1.03e6 < Bd(18) = 2^20. So HRX(level, xs, 18)
# for every nonempty small input (HRXQ).
import Base
import ./spec.bend as Sp
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./chunks.bend as C
import ./chunks2.bend as C2
import ../../proof-kit/divmod.bend as DM
import ./lz77.bend as Lz
import ./l0loop.bend as L0l
import ./enstart.bend as Es
import ./entile4.bend as Ed4
import ./entile6.bend as E6
import ./entile8.bend as E8
import ./dfi2.bend as I2
import ./sharp0.bend as Sz
import ./bign.bend as Bn
import ./bignx.bend as Bx
import ./dfw4.bend as W4
import ../roundtrip.bend as R
import ../deflate.bend as D
import ../../byte-words/lists.bend as BL
import ../../proof-kit/nat.bend as Nt

def c.pos256() -> {Nat.is_lt(0n, U32.to_nat(256)) == True{} : Bool}:
  C.g0(U32.to_nat(256), Equal.trans(Bool, Nat.is_lt(U32.to_nat(0), U32.to_nat(256)), U32.is_lt(0, 256), True{}, Equal.sym(Bool, U32.is_lt(0, 256), Nat.is_lt(U32.to_nat(0), U32.to_nat(256)), C.ult(0, 256)), {==}))

def c.big256() -> {Nat.is_lt(U32.to_nat(256), 1n+Arr.C4.Nat.up(31n, 1n)) == True{} : Bool}:
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat(256), U32.to_nat(Arr.AR.A.pow(31n))), U32.is_lt(256, Arr.AR.A.pow(31n)), True{}, Equal.sym(Bool, U32.is_lt(256, Arr.AR.A.pow(31n)), Nat.is_lt(U32.to_nat(256), U32.to_nat(Arr.AR.A.pow(31n))), C.ult(256, Arr.AR.A.pow(31n))), {==})
  C.p2le(31n, U32.to_nat(256), Equal.trans(Bool, Nat.is_lt(U32.to_nat(256), Arr.AR.P2(31n)), Nat.is_lt(U32.to_nat(256), U32.to_nat(Arr.AR.A.pow(31n))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(U32.to_nat(256), z), Arr.AR.P2(31n), U32.to_nat(Arr.AR.A.pow(31n)), Equal.sym(Nat, U32.to_nat(Arr.AR.A.pow(31n)), Arr.AR.P2(31n), Arr.AR.pow.val(31n, {==}))), h))

def F20M(q: Nat) -> {Sz.F20(q) == Nat.mul(q, 20n) : Nat}:
  match q:
    case 0n:
      {==}
    case 1n+(+p):
      Equal.cong(Nat, Nat, z => Nat.add(20n, z), Sz.F20(p), Nat.mul(p, 20n), F20M(p))

def DVg(+y: U32, dv: DM.UD(y, 256)) -> {Nat.add(Nat.mul(U32.to_nat((y / 256 : U32)), U32.to_nat(256)), U32.to_nat((y % 256 : U32))) == U32.to_nat(y) : Nat}:
  match dv:
    case (e, l):
      e

def DV256(+y: U32) -> {Nat.add(Nat.mul(U32.to_nat((y / 256 : U32)), U32.to_nat(256)), U32.to_nat((y % 256 : U32))) == U32.to_nat(y) : Nat}:
  DVg(y, DM.div.ok(y, 256, c.pos256(), c.big256()))

# 20 F <= 80 + y for the fuel F = y / 256 + 4 (y + 3 < 2^19)
def FB(+y: U32, +h: {Nat.is_lt(Nat.add(U32.to_nat(y), 3n), Arr.AR.P2(19n)) == True{} : Bool}) -> {Nat.is_lt(Sz.F20(U32.to_nat((y / 256 + 4 : U32))), 1n+Nat.add(80n, U32.to_nat(y))) == True{} : Bool}:
  +q = U32.to_nat((y / 256 : U32))
  +W = U32.to_nat(256)
  +lW = Nt.nlt.le(Nat.mul(q, W), U32.to_nat(y), L0l.jle(Nat.mul(q, W), U32.to_nat((y % 256 : U32)), U32.to_nat(y), DV256(y)))
  +lq = Nt.le.trans(q, Nat.mul(q, W), U32.to_nat(y), Nt.le.rw(q, Nat.mul(q, 1n), Nat.mul(q, W), Equal.sym(Nat, Nat.mul(q, 1n), q, Equal.trans(Nat, Nat.mul(q, 1n), Nat.mul(1n, q), q, Sz.MC(q, 1n), Arr.C4.Nat.add_zero(q))), Sz.MMG(q, 1n, W, {==})), lW)
  +e4 = Es.add4(19n, {==}, (y / 256 : U32), q, {==}, Nt.le.lt(Nat.add(q, 3n), Nat.add(U32.to_nat(y), 3n), Arr.AR.P2(19n), Nt.add.le.l(q, U32.to_nat(y), 3n, lq), h))
  +l20 = Nt.le.rw(Sz.F20(q), Nat.mul(q, 20n), U32.to_nat(y), F20M(q), Nt.le.trans(Nat.mul(q, 20n), Nat.mul(q, W), U32.to_nat(y), Sz.MMG(q, 20n, W, {==}), lW))
  Nt.le.rw(Sz.F20(U32.to_nat((y / 256 + 4 : U32))), Sz.F20(Nat.add(4n, q)), Nat.add(80n, U32.to_nat(y)), Equal.trans(Nat, Sz.F20(U32.to_nat((y / 256 + 4 : U32))), Sz.F20(Nat.add(q, 4n)), Sz.F20(Nat.add(4n, q)), Equal.cong(Nat, Nat, z => Sz.F20(z), U32.to_nat((y / 256 + 4 : U32)), Nat.add(q, 4n), e4), Equal.cong(Nat, Nat, z => Sz.F20(z), Nat.add(q, 4n), Nat.add(4n, q), Arr.C4.Nat.add_comm(q, 4n))),
    Nt.add.le.r(80n, Sz.F20(q), U32.to_nat(y), l20))

# KR's power for a level's cap
def KRP(slow: Bool) -> {Nat.is_lt(Arr.AR.P2(3n+Es.kE(slow)), 1n+Arr.AR.P2(18n)) == True{} : Bool}:
  match slow:
    case True{}:
      Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(3n+Es.kE(True{})), 1n+Arr.AR.P2(18n)), Nat.is_lt(Arr.AR.P2(18n), 1n+Arr.AR.P2(18n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Arr.AR.P2(x), 1n+Arr.AR.P2(18n)), 3n+Es.kE(True{}), 18n, {==}), Nt.le.refl(Arr.AR.P2(18n)))
    case False{}:
      Equal.trans(Bool, Nat.is_lt(Arr.AR.P2(3n+Es.kE(False{})), 1n+Arr.AR.P2(18n)), Nat.is_lt(Arr.AR.P2(17n), 1n+Arr.AR.P2(18n)), True{}, Equal.cong(Nat, Bool, x => Nat.is_lt(Arr.AR.P2(x), 1n+Arr.AR.P2(18n)), 3n+Es.kE(False{}), 17n, {==}), Nt.lt.le1(Arr.AR.P2(17n), Arr.AR.P2(18n), Arr.AR.p2.lt(17n, 18n, {==})))

# a chunk covers at most 253952 bytes past its dictionary
def CHL(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), 1n+U32.to_nat(253952)) == True{} : Bool}:
  +c = Nat.is_lt(Nat.sub(U32.to_nat(n), Nat.mul(U32.to_nat(k), U32.to_nat(253952))), U32.to_nat(253952))
  +e1 = C2.eF1.c(k, n, hS, c, {==})
  +h1 = Nt.le.rw(Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), U32.to_nat(C.ce(0, n, k)), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), E6.eAE(k, n, hS), e1)
  +h2 = Nt.le.rwb(Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), Nat.add(U32.to_nat(C.cb(0, k)), Nat.add(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(253952))), Equal.trans(Nat, Nat.add(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(253952)), Nat.add(Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), U32.to_nat(253952)), Nat.add(U32.to_nat(C.cb(0, k)), Nat.add(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(253952))), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(253952)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), Equal.sym(Nat, Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), E6.eAS(k, n, hS))), Arr.C4.Nat.add_assoc(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(253952))), h1)
  +h3 = Equal.trans(Bool, Nat.is_lt(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 1n+Nat.add(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(253952))), Nat.is_lt(Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), 1n+Nat.add(U32.to_nat(C.cb(0, k)), Nat.add(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(253952)))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), 1n+Nat.add(U32.to_nat(C.cb(0, k)), Nat.add(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(253952)))), Nat.is_lt(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 1n+Nat.add(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(253952))), E6.addl.le(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Nat.add(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(253952)))), h2)
  C2.sub.le(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(253952), h3)

# the closed budget at dm = 18
# (in 2^12 units, by bignx's R18G; the big values are only evaluated
# against their bounds)
def c18a() -> {Nat.is_lt(Nat.add(80n, U32.to_nat(253952)), 1n+Arr.C4.Nat.up(12n, 63n)) == True{} : Bool}:
  {==}

def c18b() -> {Nat.is_lt(Nat.add(4252n, Arr.AR.P2(18n)), 1n+Arr.C4.Nat.up(12n, 66n)) == True{} : Bool}:
  {==}

def c18c() -> {Nat.is_lt(U32.to_nat(253952), 1n+Arr.C4.Nat.up(12n, 62n)) == True{} : Bool}:
  {==}

def c18d() -> {Nat.is_lt(Nat.add(16n, Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0}))), 1n+Arr.C4.Nat.up(12n, 1n)) == True{} : Bool}:
  {==}

# 2^12 256 = Bd(18), generically
def c18B() -> {Arr.C4.Nat.up(12n, Arr.C4.Nat.up(6n, 4n)) == Lk.Bd(18n) : Nat}:
  Equal.trans(Nat, Arr.C4.Nat.up(12n, Arr.C4.Nat.up(6n, 4n)), Arr.C4.Nat.up(Nat.add(12n, 6n), 4n), Lk.Bd(18n), Nt.upa(12n, 6n, 4n),
    Equal.trans(Nat, Arr.C4.Nat.up(Nat.add(12n, 6n), 4n), Arr.C4.Nat.up(18n, 4n), Lk.Bd(18n), Equal.cong(Nat, Nat, m => Arr.C4.Nat.up(m, 4n), Nat.add(12n, 6n), 18n, {==}), Equal.sym(Nat, Lk.Bd(18n), Arr.C4.Nat.up(18n, 4n), Lk.Bd4(18n))))

def cR18() -> {Nat.is_lt(Nat.add(Nat.add(Nat.add(80n, U32.to_nat(253952)), Nat.add(Nat.add(4252n, Arr.AR.P2(18n)), Nat.double(U32.to_nat(253952)))), Nat.add(16n, Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0})))), Lk.Bd(18n)) == True{} : Bool}:
  Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(Nat.add(80n, U32.to_nat(253952)), Nat.add(Nat.add(4252n, Arr.AR.P2(18n)), Nat.double(U32.to_nat(253952)))), Nat.add(16n, Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0})))), Lk.Bd(18n)), Nat.is_lt(Nat.add(Nat.add(Nat.add(80n, U32.to_nat(253952)), Nat.add(Nat.add(4252n, Arr.AR.P2(18n)), Nat.double(U32.to_nat(253952)))), Nat.add(16n, Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0})))), Arr.C4.Nat.up(12n, Arr.C4.Nat.up(6n, 4n))), True{},
    Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(Nat.add(Nat.add(80n, U32.to_nat(253952)), Nat.add(Nat.add(4252n, Arr.AR.P2(18n)), Nat.double(U32.to_nat(253952)))), Nat.add(16n, Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0})))), z), Lk.Bd(18n), Arr.C4.Nat.up(12n, Arr.C4.Nat.up(6n, 4n)), Equal.sym(Nat, Arr.C4.Nat.up(12n, Arr.C4.Nat.up(6n, 4n)), Lk.Bd(18n), c18B())),
    Bx.R18G(12n, U32.to_nat(253952), Arr.AR.P2(18n), Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0})), c18a(), c18b(), c18c(), c18d()))

# rc and rm by their definitions (generic, so callers never unfold them)
def RCF(+F: Nat, +Ex: Nat, +N: Nat, +B: Nat, +X: Nat, +h: {Nat.is_lt(Nat.add(Sz.F20(F), Nat.add(Sz.KR(Ex), Nat.double(Nat.sub(N, B)))), 1n+X) == True{} : Bool}) -> {Nat.is_lt(Sz.rc(F, Ex, N, B), 1n+X) == True{} : Bool}:
  h

def KRF(+Ex: Nat, +X: Nat, +h: {Nat.is_lt(Nat.add(4252n, Arr.AR.P2(3n+Ex)), 1n+X) == True{} : Bool}) -> {Nat.is_lt(Sz.KR(Ex), 1n+X) == True{} : Bool}:
  h

def RMI(+R: Nat, +a: Wr.AW, +Bv: Nat, +h: {Nat.is_lt(Nat.add(R, Nat.add(16n, Sk.hn(Wr.aw.h(a)))), Bv) == True{} : Bool}) -> {I2.rm(R, a, Bv) == True{} : Bool}:
  h

# Exported: chunk k's room budget at any dm with Bd(dm) above the closed bound
def HRKG(+k: U32, +n: U32, +count: U32, +S: Arr.D.BT, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +dm: Nat, +hB: {Nat.is_lt(Nat.add(Nat.add(Nat.add(80n, U32.to_nat(253952)), Nat.add(Nat.add(4252n, Arr.AR.P2(18n)), Nat.double(U32.to_nat(253952)))), Nat.add(16n, Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0})))), Lk.Bd(dm)) == True{} : Bool}) -> W4.HRK(k, n, count, S, lazy, nice, ch, slow, dm):
  +eY = Arr.BP.U.sub((C.ce(0, n, k) - C.cb(0, k) : U32), (C.cs(0, k) - C.cb(0, k) : U32), Nt.le.flip(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), E6.SLN(k, n, hS)))
  +hL = CHL(k, n, hS)
  +hY = Nt.le.rw(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) : U32)), Nat.sub(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), U32.to_nat(253952), eY, hL)
  +hY3 = Nt.le.lt(Nat.add(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) : U32)), 3n), Nat.add(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 3n), Arr.AR.P2(19n), Nt.add.le.l(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) : U32)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 3n, Nt.le.rw(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) : U32)), Nat.sub(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), eY, C2.sub.le0(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))))), E6.HNB(k, n, hS))
  +lF = Nt.le.trans(Sz.F20(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32)) / 256 + 4 : U32))), Nat.add(80n, U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) : U32))), Nat.add(80n, U32.to_nat(253952)), FB(((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) : U32), hY3), Nt.add.le.r(80n, U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32) : U32)), U32.to_nat(253952), hY))
  +lK = KRF(Es.kE(slow), Nat.add(4252n, Arr.AR.P2(18n)), Nt.add.le.r(4252n, Arr.AR.P2(3n+Es.kE(slow)), Arr.AR.P2(18n), KRP(slow)))
  +lD = Lz.dbl.le(Nat.sub(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), U32.to_nat(253952), hL)
  +lR = Nt.add.le(Sz.F20(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32)) / 256 + 4 : U32))), Nat.add(Sz.KR(Es.kE(slow)), Nat.double(Nat.sub(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))))), Nat.add(80n, U32.to_nat(253952)), Nat.add(Nat.add(4252n, Arr.AR.P2(18n)), Nat.double(U32.to_nat(253952))), lF, Nt.add.le(Sz.KR(Es.kE(slow)), Nat.double(Nat.sub(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)))), Nat.add(4252n, Arr.AR.P2(18n)), Nat.double(U32.to_nat(253952)), lK, lD))
  +lR2 = RCF(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32)) / 256 + 4 : U32)), Es.kE(slow), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), Nat.add(Nat.add(80n, U32.to_nat(253952)), Nat.add(Nat.add(4252n, Arr.AR.P2(18n)), Nat.double(U32.to_nat(253952)))), lR)
  RMI(Sz.rc(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32)) / 256 + 4 : U32)), Es.kE(slow), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), Wr.AW{[], 65536, 0, 0, 0}, Lk.Bd(dm), Nt.le.lt(Nat.add(Sz.rc(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32)) / 256 + 4 : U32)), Es.kE(slow), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), Nat.add(16n, Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0})))), Nat.add(Nat.add(Nat.add(80n, U32.to_nat(253952)), Nat.add(Nat.add(4252n, Arr.AR.P2(18n)), Nat.double(U32.to_nat(253952)))), Nat.add(16n, Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0})))), Lk.Bd(dm), Nt.add.le.l(Sz.rc(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) : U32) - (C.cs(0, k) - C.cb(0, k) : U32)) / 256 + 4 : U32)), Es.kE(slow), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), Nat.add(Nat.add(80n, U32.to_nat(253952)), Nat.add(Nat.add(4252n, Arr.AR.P2(18n)), Nat.double(U32.to_nat(253952)))), Nat.add(16n, Sk.hn(Wr.aw.h(Wr.AW{[], 65536, 0, 0, 0}))), lR2), hB))

# Exported: the room budgets of chunks k, k - 1, .., 0 (k = p)
def HRPQ(p: Nat, +k: U32, +n: U32, +count: U32, +S: Arr.D.BT, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, +hk: {U32.to_nat(k) == p : Nat}, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> W4.HRP(1n+p, k, n, count, S, lazy, nice, ch, slow, 18n):
  match p:
    case 0n:
      (HRKG(k, n, count, S, lazy, nice, ch, slow, hS, 18n, cR18()), {==})
    case 1n+(+q):
      (HRKG(k, n, count, S, lazy, nice, ch, slow, hS, 18n, cR18()), HRPQ(q, (k - 1 : U32), n, count, S, lazy, nice, ch, slow, C2.dec1(k, q, hk), E8.HS1(k, n, q, hk, hS)))

def HTR2(+m: Nat, +Pm: Nat, +e: {m == 1n+Pm : Nat}, +k: U32, +n: U32, +count: U32, +S: Arr.D.BT, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool, hr: W4.HRP(1n+Pm, k, n, count, S, lazy, nice, ch, slow, 18n)) -> W4.HRP(m, k, n, count, S, lazy, nice, ch, slow, 18n):
  %Equal.sym(Nat, m, 1n+Pm, e) : W4.HRP(_, k, n, count, S, lazy, nice, ch, slow, 18n)
  hr

# the room budgets of a nonempty input's chunks (n <= 2^24)
def HRN(+n: U32, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hN: {Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +S: Arr.D.BT, +lazy: U32, +nice: U32, +ch: U32, +slow: Bool)
    -> W4.HRP(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, lazy, nice, ch, slow, 18n):
  +Qn = U32.to_nat(((n + 253951) / 253952 : U32))
  +Pm = Nat.sub(Qn, 1n)
  +sp = C2.succ.pred(Qn, C2.OKT.p(n, hz, hN))
  +ec = Equal.trans(Nat, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Qn, 1n+Pm, C.cnt.q(n, hz), sp)
  +hk = C2.dec1(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), Pm, ec)
  +K0 = U32.to_nat((D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32))
  +hS = C2.mlt.rw(K0, Pm, U32.to_nat(253952), U32.to_nat(n), hk, C2.OKT.d(n, hN, Pm, sp, DM.div.ok((n + 253951 : U32), 253952, C.c.pos(), C.c.big())))
  HTR2(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Pm, ec, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, lazy, nice, ch, slow, HRPQ(Pm, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), n, D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), S, lazy, nice, ch, slow, hk, hS))

# Exported: the room budgets at dm = 18 for every nonempty small input
def HRXQ(+level: U32, +x0: U32, +xt: List<&2, U32>, +ok: {BL.small(Con{x0, xt}) == True{} : Bool}) -> W4.HRX(level, Con{x0, xt}, 18n):
  +rs = Lk.rev_onto(Con{x0, xt}, [])
  +n = Lk.posn(Con{x0, xt}, 0)
  +hb = Lk.small.bd(Con{x0, xt}, ok)
  +eN = Lk.posn.ok(23n, {==}, Con{x0, xt}, [], 0, {==}, hb)
  +hM = Lk.SM(23n, {==}, {==}, {==}, Con{x0, xt}, [], 0, {==}, ok, {==})
  +hM2 = Equal.trans(Bool, Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(24n)), Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(1n+23n)), True{}, Equal.cong(Nat, Bool, e => Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(e)), 24n, 1n+23n, {==}), hM)
  +hN = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), 1n+Arr.AR.P2(24n)), Nat.is_lt(Pk.lenn(rs), 1n+Arr.AR.P2(24n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+Arr.AR.P2(24n)), U32.to_nat(n), Pk.lenn(rs), eN), hM2)
  HRN(n, Ed4.nz(x0, xt, n, eN), hN, Pk.packr(23n, rs), Ed4.cfl(level), Ed4.cfn(level), Ed4.cfc(level), Ed4.cfs(level))
