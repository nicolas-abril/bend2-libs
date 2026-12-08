# L7, encoder chunks, part 13: chunk k of compress's list (chunks2's ckL)
# as entile2's CP: its arithmetic (start, end, dictionary as Nats), its
# copy's facts for CK2 (lzt's IB, enstart's MTI, the depth bounds at d = 17,
# Db = 19), its bytes as input segments (enhist's PSEG) and its run's end
# (enfuel2's HEND). The per-chunk DFH (df_1 per block) stays an argument
# (WK). See PROOF-PLAN.md (Encoder chunks, part 5).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/divmod.bend as DM
import ./lzt.bend as T
import ./lzp.bend as P
import ./lzs.bend as S
import ./lzl.bend as Z
import ../../proof-kit/lists.bend as Lk
import ./tables.bend as Tb
import ./writer.bend as Wr
import ./enbk.bend as Eb
import ./enloop.bend as El
import ./enstart.bend as Es
import ./enfuel2.bend as Fu2
import ./enhist.bend as Eh
import ./entile2.bend as E2
import ./entile3.bend as E3
import ./chunks.bend as C
import ./chunks2.bend as C2
import ../deflate.bend as D
import ../../proof-kit/nat.bend as Nt

# Nat
# ---

def subadd(x: Nat, +b: Nat) -> {Nat.sub(Nat.add(x, b), x) == b : Nat}:
  match x:
    case 0n:
      DM.sub0(b)
    case 1n+(+y):
      subadd(y, b)

def subsub(+a: Nat, +b: Nat, +h: {Nat.is_lt(a, b) == False{} : Bool}) -> {Nat.sub(a, Nat.sub(a, b)) == b : Nat}:
  +c = Nat.sub(a, b)
  +e1 = Equal.trans(Nat, Nat.add(c, b), Nat.add(b, c), a, Arr.C4.Nat.add_comm(c, b), DM.add_sub(b, a, h))
  Equal.trans(Nat, Nat.sub(a, c), Nat.sub(Nat.add(c, b), c), b, Equal.cong(Nat, Nat, z => Nat.sub(z, c), a, Nat.add(c, b), Equal.sym(Nat, Nat.add(c, b), a, e1)), subadd(c, b))

def addl.le(B: Nat, +X: Nat, +Y: Nat) -> {Nat.is_lt(Nat.add(B, X), 1n+Nat.add(B, Y)) == Nat.is_lt(X, 1n+Y) : Bool}:
  match B:
    case 0n:
      {==}
    case 1n+(+b):
      addl.le(b, X, Y)

def lt.add3(x: Nat) -> {Nat.is_lt(x, Nat.add(x, U32.to_nat(3))) == True{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      lt.add3(y)

def ltirr(x: Nat) -> {Nat.is_lt(x, x) == False{} : Bool}:
  match x:
    case 0n:
      {==}
    case 1n+(+y):
      ltirr(y)

def cX19() -> {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), 3n), Arr.AR.P2(19n)) == True{} : Bool}:
  {==}

def cX17() -> {Nat.is_lt(1n+Pk.q4(4n+Nat.add(U32.to_nat(32768), U32.to_nat(253952))), Arr.AR.P2(17n)) == True{} : Bool}:
  {==}

# Chunk k's positions (S = k C its start, B its base, D its dictionary, E its end)
# ------------------------------------------------------------------------------

def BLS(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(C.cb(0, k)), 1n+Nat.mul(U32.to_nat(k), U32.to_nat(253952))) == True{} : Bool}:
  C2.kBS(k, n, hS, C2.dF1(k, n, hS))

def BLE(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(C.cb(0, k)), 1n+U32.to_nat(C.ce(0, n, k))) == True{} : Bool}:
  Nt.le.trans(U32.to_nat(C.cb(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.ce(0, n, k)), BLS(k, n, hS), C2.eF3(k, n, hS))

def eSt(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)) == Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cb(0, k))) : Nat}:
  +es = C2.es(k, n, hS)
  +hb = Nt.le.rwb(U32.to_nat(C.cb(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cs(0, k)), Equal.sym(Nat, U32.to_nat(C.cs(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), es), BLS(k, n, hS))
  Equal.trans(Nat, U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), Nat.sub(U32.to_nat(C.cs(0, k)), U32.to_nat(C.cb(0, k))), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cb(0, k))), Arr.BP.U.sub(C.cs(0, k), C.cb(0, k), Nt.le.flip(U32.to_nat(C.cb(0, k)), U32.to_nat(C.cs(0, k)), hb)), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(C.cb(0, k))), U32.to_nat(C.cs(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), es))

# the chunk's start in its copy is its dictionary's length
def eSD(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)) == U32.to_nat(C.cd(0, k)) : Nat}:
  +d1 = C2.dF1(k, n, hS)
  Equal.trans(Nat, U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cb(0, k))), U32.to_nat(C.cd(0, k)), eSt(k, n, hS),
    Equal.trans(Nat, Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cb(0, k))), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)))), U32.to_nat(C.cd(0, k)), Equal.cong(Nat, Nat, z => Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), z), U32.to_nat(C.cb(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k))), C2.kB(k, n, hS, d1)),
      subsub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cd(0, k)), Nt.le.flip(U32.to_nat(C.cd(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), d1))))

def eNk(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)) == Nat.sub(U32.to_nat(C.ce(0, n, k)), U32.to_nat(C.cb(0, k))) : Nat}:
  Arr.BP.U.sub(C.ce(0, n, k), C.cb(0, k), Nt.le.flip(U32.to_nat(C.cb(0, k)), U32.to_nat(C.ce(0, n, k)), BLE(k, n, hS)))

def eAE(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))) == U32.to_nat(C.ce(0, n, k)) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), Nat.add(U32.to_nat(C.cb(0, k)), Nat.sub(U32.to_nat(C.ce(0, n, k)), U32.to_nat(C.cb(0, k)))), U32.to_nat(C.ce(0, n, k)), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(C.cb(0, k)), z), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Nat.sub(U32.to_nat(C.ce(0, n, k)), U32.to_nat(C.cb(0, k))), eNk(k, n, hS)), DM.add_sub(U32.to_nat(C.cb(0, k)), U32.to_nat(C.ce(0, n, k)), Nt.le.flip(U32.to_nat(C.cb(0, k)), U32.to_nat(C.ce(0, n, k)), BLE(k, n, hS))))

def eAS(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))) == Nat.mul(U32.to_nat(k), U32.to_nat(253952)) : Nat}:
  Equal.trans(Nat, Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), Nat.add(U32.to_nat(C.cb(0, k)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cb(0, k)))), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Equal.cong(Nat, Nat, z => Nat.add(U32.to_nat(C.cb(0, k)), z), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), Nat.sub(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.cb(0, k))), eSt(k, n, hS)), DM.add_sub(U32.to_nat(C.cb(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nt.le.flip(U32.to_nat(C.cb(0, k)), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), BLS(k, n, hS))))

# start <= n in the copy
def SLN(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), 1n+U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))) == True{} : Bool}:
  +l1 = Nt.le.rwb(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(C.ce(0, n, k)), Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), Equal.sym(Nat, Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), U32.to_nat(C.ce(0, n, k)), eAE(k, n, hS)), C2.eF3(k, n, hS))
  +l2 = C2.le.rw(Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), Nat.mul(U32.to_nat(k), U32.to_nat(253952)), Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), eAS(k, n, hS), l1)
  Equal.trans(Bool, Nat.is_lt(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), 1n+U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), Nat.is_lt(Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), 1n+Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)))), True{}, Equal.sym(Bool, Nat.is_lt(Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32))), 1n+Nat.add(U32.to_nat(C.cb(0, k)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)))), Nat.is_lt(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), 1n+U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), addl.le(U32.to_nat(C.cb(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)))), l2)

def LXk(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 1n+Nat.add(U32.to_nat(32768), U32.to_nat(253952))) == True{} : Bool}:
  C2.kX(k, n, hS, C2.dF1(k, n, hS), C2.dF2(k, n, hS))

def HNB(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(Nat.add(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 3n), Arr.AR.P2(19n)) == True{} : Bool}:
  C2.lelt(Nat.add(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 3n), Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), 3n), Arr.AR.P2(19n), Nt.add.le.l(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Nat.add(U32.to_nat(32768), U32.to_nat(253952)), 3n, LXk(k, n, hS)), cX19())

def HZg(+Y: Nat, +Xc: Nat, +LX: {Nat.is_lt(Y, 1n+Xc) == True{} : Bool}, +hc: {Nat.is_lt(1n+Pk.q4(4n+Xc), Arr.AR.P2(17n)) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.q4(4n+Y), Arr.AR.P2(17n)) == True{} : Bool}:
  C2.lelt(1n+Pk.q4(4n+Y), 1n+Pk.q4(4n+Xc), Arr.AR.P2(17n), C2.q4.mono(4n+Y, 4n+Xc, LX), hc)

def HZ(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.q4(4n+U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), Arr.AR.P2(17n)) == True{} : Bool}:
  HZg(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Nat.add(U32.to_nat(32768), U32.to_nat(253952)), LXk(k, n, hS), cX17())

def HX(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Arr.AR.P2(19n)) == True{} : Bool}:
  Arr.V.Lt.mono(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 3n, Arr.AR.P2(19n), HNB(k, n, hS))

def HZ0(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.q4(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), Arr.AR.P2(17n)) == True{} : Bool}:
  C2.lelt(1n+Pk.q4(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), 1n+Pk.q4(4n+U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), Arr.AR.P2(17n), C2.q4.mono(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 4n+U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Nt.le.addl(4n, U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)))), HZ(k, n, hS))

def EJ0(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {U32.to_nat(((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32)) == 0n : Nat}:
  +eD = eSD(k, n, hS)
  +h = Equal.trans(Bool, Nat.is_lt(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(C.cd(0, k))), Nat.is_lt(U32.to_nat(C.cd(0, k)), U32.to_nat(C.cd(0, k))), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(C.cd(0, k))), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(C.cd(0, k)), eD), ltirr(U32.to_nat(C.cd(0, k))))
  Equal.trans(Nat, U32.to_nat(((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32)), Nat.sub(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(C.cd(0, k))), 0n, Arr.BP.U.sub((C.cs(0, k) - C.cb(0, k) : U32), C.cd(0, k), h),
    Equal.trans(Nat, Nat.sub(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(C.cd(0, k))), Nat.sub(U32.to_nat(C.cd(0, k)), U32.to_nat(C.cd(0, k))), 0n, Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(C.cd(0, k))), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(C.cd(0, k)), eD), C2.sub.self(U32.to_nat(C.cd(0, k)))))

def DLN(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(C.cd(0, k)), 1n+U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))) == True{} : Bool}:
  C2.le.rw(U32.to_nat(C.cd(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Equal.sym(Nat, U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(C.cd(0, k)), eSD(k, n, hS)), SLN(k, n, hS))

# CK2's hb: the dictionary's inserts read inside the copy
def HB(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {T.ib(U32.to_nat(C.cd(0, k)), 17n, ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32)) == True{} : Bool}:
  T.IB(U32.to_nat(C.cd(0, k)), 17n, ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), 0n, U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), 19n, EJ0(k, n, hS), DLN(k, n, hS), {==}, HX(k, n, hS), HZ0(k, n, hS))

# CK2's hM: the dictionary's tables
def HM(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +S: Arr.D.BT) -> {Bool.and(T.tle2(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32))), P.mperf(T.iloop(U32.to_nat(C.cd(0, k)), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), Pk.Zt(17n), Pk.Zt(15n), ((C.cs(0, k) - C.cb(0, k) : U32) - C.cd(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32)))) == True{} : Bool}:
  +eD = eSD(k, n, hS)
  Es.MTI(C.cd(0, k), 17n, C.cpT(U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), 23n, S, 17n, Pk.Zt(17n), U32.to_nat((C.cb(0, k) >> 2n : U32)), U32.to_nat(0)), (C.cs(0, k) - C.cb(0, k) : U32), (C.ce(0, n, k) - C.cb(0, k) : U32), 0n, 19n, EJ0(k, n, hS), C2.le.rw(U32.to_nat(C.cd(0, k)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), Equal.sym(Nat, U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat(C.cd(0, k)), eD), Nt.le.refl(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)))), {==}, C2.lelt(U32.to_nat((C.cs(0, k) - C.cb(0, k) : U32)), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Arr.AR.P2(19n), SLN(k, n, hS), HX(k, n, hS)))

# PSEG's hJ for any J up to the chunk's end
def QNW(+k: U32, +n: U32, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}, +J: Nat, +hJ: {Nat.is_lt(J, 1n+U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))) == True{} : Bool}) -> {Nat.is_lt(Pk.q4(J), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))) == True{} : Bool}:
  +LX = LXk(k, n, hS)
  +Y3 = Nat.add(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat(3))
  +X3 = Nat.add(Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3))
  +ay = Nt.add.le.l(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Nat.add(U32.to_nat(32768), U32.to_nat(253952)), U32.to_nat(3), LX)
  +eY = Arr.BP.U.add((C.ce(0, n, k) - C.cb(0, k) : U32), 3, C2.lelt(Y3, X3, Arr.C4.Nat.up(32n, 1n), ay, C2.cf.a()))
  +LY = C2.le.rw(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) + 3 : U32)), Y3, X3, eY, ay)
  +LZ = C2.le.rw(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32)), Pk.q4(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) + 3 : U32))), Pk.q4(X3), Pk.idx.q((C.ce(0, n, k) - C.cb(0, k) + 3 : U32)), C2.q4.mono(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) + 3 : U32)), X3, LY))
  +aw = Nt.add.le.l(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32)), Pk.q4(X3), U32.to_nat(3), LZ)
  +eW = Arr.BP.U.add(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32), 3, C2.lelt(Nat.add(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32)), U32.to_nat(3)), Nat.add(Pk.q4(X3), U32.to_nat(3)), Arr.C4.Nat.up(32n, 1n), aw, C2.cf.b()))
  +V = Nat.add(Pk.q4(Y3), U32.to_nat(3))
  +eQ = Equal.trans(Nat, U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32)), Pk.q4(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) + 3 : U32))), Pk.q4(Y3), Pk.idx.q((C.ce(0, n, k) - C.cb(0, k) + 3 : U32)), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((C.ce(0, n, k) - C.cb(0, k) + 3 : U32)), Y3, eY))
  +eNW = Equal.trans(Nat, U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), Nat.add(U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32)), U32.to_nat(3)), V, eW, Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(3)), U32.to_nat(((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n : U32)), Pk.q4(Y3), eQ))
  +c1 = C2.q4.mono(J, U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), hJ)
  +c2 = C2.q4.mono(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), Y3, Nt.le.addr(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32)), U32.to_nat(3)))
  +lt = C2.lelt(Pk.q4(J), Pk.q4(Y3), V, Nt.le.trans(Pk.q4(J), Pk.q4(U32.to_nat((C.ce(0, n, k) - C.cb(0, k) : U32))), Pk.q4(Y3), c1, c2), lt.add3(Pk.q4(Y3)))
  Equal.trans(Bool, Nat.is_lt(Pk.q4(J), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32))), Nat.is_lt(Pk.q4(J), V), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Pk.q4(J), z), U32.to_nat((((C.ce(0, n, k) - C.cb(0, k) + 3) >> 2n) + 3 : U32)), V, eNW), lt)

