# compress reads only the bytes it is given, part 2: every chunk copy of a
# batch (dict + n bytes, dict + n <= 2^24) reads words below 2^D when
# dict + n + 15 < 4 2^D: the okD of chunks.bend at any such depth D
# (bchunk.bend's OKT is the depth-23 case), n = 0 included.
import Base
import ../../deflate/proof/array.bend as Arr
import ../../deflate/proof/packed.bend as Pk
import ../../deflate/proof/link.bend as Lk
import ../../deflate/proof/divmod.bend as DM
import ../../deflate/proof/stored.bend as Sd
import ../../deflate/proof/chunks.bend as C
import ../../deflate/proof/chunks2.bend as C2
import ../../deflate/proof/bgeo.bend as Gm
import ../../deflate/proof/bgeok.bend as Bk
import ../../deflate/proof/bchunk.bend as Bc
import ../../deflate/deflate.bend as D

# The arithmetic
# --------------

# with 4c <= E <= L and L + 15 < 4B: c + (q4(E - 4c + 3) + 3) <= B
def ARI(+c: Nat, +E: Nat, +L: Nat, +B: Nat, +hle: {Nat.is_lt(E, Nat.double(Nat.double(c))) == False{} : Bool}, +hE: {Nat.is_lt(E, 1n+L) == True{} : Bool}, +hB: {Nat.is_lt(Nat.add(L, 15n), Nat.double(Nat.double(B))) == True{} : Bool}) -> {Nat.is_lt(Nat.add(c, Nat.add(Pk.q4(Nat.add(Nat.sub(E, Nat.double(Nat.double(c))), 3n)), 3n)), 1n+B) == True{} : Bool}:
  +dc = Nat.double(Nat.double(c))
  +J = Nat.add(Nat.sub(E, dc), 3n)
  +X = Nat.add(E, 3n)
  +s1 = C.q4.sh(c, J)
  +s2 = Equal.trans(Nat, Nat.add(dc, J), Nat.add(Nat.add(dc, Nat.sub(E, dc)), 3n), X, Equal.sym(Nat, Nat.add(Nat.add(dc, Nat.sub(E, dc)), 3n), Nat.add(dc, J), Arr.C4.Nat.add_assoc(dc, Nat.sub(E, dc), 3n)), Equal.cong(Nat, Nat, z => Nat.add(z, 3n), Nat.add(dc, Nat.sub(E, dc)), E, C.add_sub(dc, E, hle)))
  +s3 = Equal.trans(Nat, Nat.add(c, Nat.add(Pk.q4(J), 3n)), Nat.add(Nat.add(c, Pk.q4(J)), 3n), Nat.add(Pk.q4(X), 3n), Equal.sym(Nat, Nat.add(Nat.add(c, Pk.q4(J)), 3n), Nat.add(c, Nat.add(Pk.q4(J), 3n)), Arr.C4.Nat.add_assoc(c, Pk.q4(J), 3n)),
    Equal.cong(Nat, Nat, z => Nat.add(z, 3n), Nat.add(c, Pk.q4(J)), Pk.q4(X), Equal.trans(Nat, Nat.add(c, Pk.q4(J)), Pk.q4(Nat.add(dc, J)), Pk.q4(X), Equal.sym(Nat, Pk.q4(Nat.add(dc, J)), Nat.add(c, Pk.q4(J)), s1), Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(dc, J), X, s2))))
  +s4 = Equal.trans(Nat, Nat.add(Pk.q4(X), 3n), Nat.add(3n, Pk.q4(X)), Pk.q4(Nat.add(Nat.double(Nat.double(3n)), X)), Arr.C4.Nat.add_comm(Pk.q4(X), 3n), Equal.sym(Nat, Pk.q4(Nat.add(Nat.double(Nat.double(3n)), X)), Nat.add(3n, Pk.q4(X)), C.q4.sh(3n, X)))
  +s5 = Equal.trans(Nat, Nat.add(Nat.double(Nat.double(3n)), X), 15n+E, Nat.add(E, 15n), Equal.cong(Nat, Nat, z => 12n+z, X, 3n+E, Arr.C4.Nat.add_comm(E, 3n)), Arr.C4.Nat.add_comm(15n, E))
  +eV = Equal.trans(Nat, Nat.add(c, Nat.add(Pk.q4(J), 3n)), Nat.add(Pk.q4(X), 3n), Pk.q4(Nat.add(E, 15n)), s3, Equal.trans(Nat, Nat.add(Pk.q4(X), 3n), Pk.q4(Nat.add(Nat.double(Nat.double(3n)), X)), Pk.q4(Nat.add(E, 15n)), s4, Equal.cong(Nat, Nat, z => Pk.q4(z), Nat.add(Nat.double(Nat.double(3n)), X), Nat.add(E, 15n), s5)))
  +hEB = C2.lelt(Nat.add(E, 15n), Nat.add(L, 15n), Nat.double(Nat.double(B)), C2.add.le.l(E, L, 15n, hE), hB)
  C2.lt.le(Nat.add(c, Nat.add(Pk.q4(J), 3n)), B, C2.lt.rw(Nat.add(c, Nat.add(Pk.q4(J), 3n)), Pk.q4(Nat.add(E, 15n)), B, eV, Pk.q4.lt(Nat.add(E, 15n), B, hEB)))

# One chunk
# ---------

# chunk k's copy starts at word CK.c(dict, k) = q4(cs - cd), cb = 4c
def CK.c(+dict: U32, +k: U32) -> Nat:
  Pk.q4(Nat.sub(U32.to_nat(C.cs(dict, k)), U32.to_nat(C.cd(dict, k))))

def CK.eI(+dict: U32, +k: U32) -> {U32.to_nat((C.cb(dict, k) >> 2n : U32)) == CK.c(dict, k) : Nat}:
  +cb = C.cb(dict, k)
  Equal.trans(Nat, U32.to_nat((cb >> 2n : U32)), Pk.q4(U32.to_nat(cb)), CK.c(dict, k), Pk.idx.q(cb), Equal.trans(Nat, Pk.q4(U32.to_nat(cb)), Pk.q4(Nat.double(Nat.double(CK.c(dict, k)))), CK.c(dict, k), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat(cb), Nat.double(Nat.double(CK.c(dict, k))), Gm.G.kB(dict, k)), C2.q4.dd(CK.c(dict, k))))

# the copy's word count, (q4(ce - 4c + 3) + 3), in three steps
def CK.eY(+dict: U32, +k: U32, +n: U32, +hF1: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Nat.add(U32.to_nat(C.cs(dict, k)), U32.to_nat(253952))) == True{} : Bool}, +hF3: {Nat.is_lt(U32.to_nat(C.cs(dict, k)), 1n+U32.to_nat(C.ce(dict, n, k))) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) + 3 : U32)) == Nat.add(U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) : U32)), U32.to_nat(3)) : Nat}:
  +LX = Gm.G.LXk(dict, k, n, hF1, hF3, hE)
  +ay = C2.add.le.l(U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) : U32)), Nat.add(Nat.add(U32.to_nat(32768), 3n), U32.to_nat(253952)), U32.to_nat(3), LX)
  Arr.BP.U.add((C.ce(dict, n, k) - C.cb(dict, k) : U32), 3, C2.lelt(Nat.add(U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) : U32)), U32.to_nat(3)), Nat.add(Nat.add(Nat.add(U32.to_nat(32768), 3n), U32.to_nat(253952)), U32.to_nat(3)), Arr.C4.Nat.up(32n, 1n), ay, Gm.G.cfa()))

def CK.eW(+dict: U32, +k: U32, +n: U32, +hF1: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Nat.add(U32.to_nat(C.cs(dict, k)), U32.to_nat(253952))) == True{} : Bool}, +hF3: {Nat.is_lt(U32.to_nat(C.cs(dict, k)), 1n+U32.to_nat(C.ce(dict, n, k))) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)) == Nat.add(U32.to_nat(((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n : U32)), U32.to_nat(3)) : Nat}:
  +LY = Gm.G.kY(dict, k, n, Gm.G.LXk(dict, k, n, hF1, hF3, hE))
  +LZ = C2.le.rw(U32.to_nat(((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n : U32)), Pk.q4(U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) + 3 : U32))), Pk.q4(Nat.add(Nat.add(Nat.add(U32.to_nat(32768), 3n), U32.to_nat(253952)), U32.to_nat(3))), Pk.idx.q((C.ce(dict, n, k) - C.cb(dict, k) + 3 : U32)), C2.q4.mono(U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) + 3 : U32)), Nat.add(Nat.add(Nat.add(U32.to_nat(32768), 3n), U32.to_nat(253952)), U32.to_nat(3)), LY))
  +aw = C2.add.le.l(U32.to_nat(((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n : U32)), Pk.q4(Nat.add(Nat.add(Nat.add(U32.to_nat(32768), 3n), U32.to_nat(253952)), U32.to_nat(3))), U32.to_nat(3), LZ)
  Arr.BP.U.add(((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n : U32), 3, C2.lelt(Nat.add(U32.to_nat(((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n : U32)), U32.to_nat(3)), Nat.add(Pk.q4(Nat.add(Nat.add(Nat.add(U32.to_nat(32768), 3n), U32.to_nat(253952)), U32.to_nat(3))), U32.to_nat(3)), Arr.C4.Nat.up(32n, 1n), aw, Gm.G.cfb()))

def CK.eS(+dict: U32, +k: U32, +n: U32, +hF1: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Nat.add(U32.to_nat(C.cs(dict, k)), U32.to_nat(253952))) == True{} : Bool}, +hF3: {Nat.is_lt(U32.to_nat(C.cs(dict, k)), 1n+U32.to_nat(C.ce(dict, n, k))) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) : U32)) == Nat.sub(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))) : Nat}:
  Equal.trans(Nat, U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) : U32)), Nat.sub(U32.to_nat(C.ce(dict, n, k)), U32.to_nat(C.cb(dict, k))), Nat.sub(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))), Gm.G.eNk(dict, k, n, hF1, hF3, hE), Equal.cong(Nat, Nat, z => Nat.sub(U32.to_nat(C.ce(dict, n, k)), z), U32.to_nat(C.cb(dict, k)), Nat.double(Nat.double(CK.c(dict, k))), Gm.G.kB(dict, k)))

def CK.eY2(+dict: U32, +k: U32, +n: U32, +hF1: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Nat.add(U32.to_nat(C.cs(dict, k)), U32.to_nat(253952))) == True{} : Bool}, +hF3: {Nat.is_lt(U32.to_nat(C.cs(dict, k)), 1n+U32.to_nat(C.ce(dict, n, k))) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {U32.to_nat(((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n : U32)) == Pk.q4(Nat.add(Nat.sub(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))), U32.to_nat(3))) : Nat}:
  +e1 = Equal.trans(Nat, U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) + 3 : U32)), Nat.add(U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) : U32)), U32.to_nat(3)), Nat.add(Nat.sub(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))), U32.to_nat(3)), CK.eY(dict, k, n, hF1, hF3, hE), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(3)), U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) : U32)), Nat.sub(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))), CK.eS(dict, k, n, hF1, hF3, hE)))
  Equal.trans(Nat, U32.to_nat(((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n : U32)), Pk.q4(U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) + 3 : U32))), Pk.q4(Nat.add(Nat.sub(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))), U32.to_nat(3))), Pk.idx.q((C.ce(dict, n, k) - C.cb(dict, k) + 3 : U32)), Equal.cong(Nat, Nat, z => Pk.q4(z), U32.to_nat((C.ce(dict, n, k) - C.cb(dict, k) + 3 : U32)), Nat.add(Nat.sub(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))), U32.to_nat(3)), e1))

def CK.eN(+dict: U32, +k: U32, +n: U32, +hF1: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Nat.add(U32.to_nat(C.cs(dict, k)), U32.to_nat(253952))) == True{} : Bool}, +hF3: {Nat.is_lt(U32.to_nat(C.cs(dict, k)), 1n+U32.to_nat(C.ce(dict, n, k))) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)) == Nat.add(Pk.q4(Nat.add(Nat.sub(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))), U32.to_nat(3))), U32.to_nat(3)) : Nat}:
  Equal.trans(Nat, U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32)), Nat.add(U32.to_nat(((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n : U32)), U32.to_nat(3)), Nat.add(Pk.q4(Nat.add(Nat.sub(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))), U32.to_nat(3))), U32.to_nat(3)), CK.eW(dict, k, n, hF1, hF3, hE), Equal.cong(Nat, Nat, z => Nat.add(z, U32.to_nat(3)), U32.to_nat(((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n : U32)), Pk.q4(Nat.add(Nat.sub(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))), U32.to_nat(3))), CK.eY2(dict, k, n, hF1, hF3, hE)))

def CK.b3(+x: Nat) -> {Nat.add(Pk.q4(Nat.add(x, U32.to_nat(3))), U32.to_nat(3)) == Nat.add(Pk.q4(Nat.add(x, 3n)), 3n) : Nat}:
  {==}

# 4c <= ce
def CK.hle(+dict: U32, +k: U32, +n: U32, +hF1: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Nat.add(U32.to_nat(C.cs(dict, k)), U32.to_nat(253952))) == True{} : Bool}, +hF3: {Nat.is_lt(U32.to_nat(C.cs(dict, k)), 1n+U32.to_nat(C.ce(dict, n, k))) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Arr.AR.P2(24n)) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), Nat.double(Nat.double(CK.c(dict, k)))) == False{} : Bool}:
  +E = U32.to_nat(C.ce(dict, n, k))
  +cb = U32.to_nat(C.cb(dict, k))
  Equal.trans(Bool, Nat.is_lt(E, Nat.double(Nat.double(CK.c(dict, k)))), Nat.is_lt(E, cb), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(E, z), Nat.double(Nat.double(CK.c(dict, k))), cb, Equal.sym(Nat, cb, Nat.double(Nat.double(CK.c(dict, k))), Gm.G.kB(dict, k))), C2.le.flip(cb, E, Gm.G.BLE(dict, k, n, hF1, hF3, hE)))

# chunk k's copy: from word cb / 4, its word count; both below 2^D (and the
# count below 2^17), from bgeo's chunk facts and ce <= dict + n
def CHK.D(+dict: U32, +k: U32, +n: U32, +hF1: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Nat.add(U32.to_nat(C.cs(dict, k)), U32.to_nat(253952))) == True{} : Bool}, +hF3: {Nat.is_lt(U32.to_nat(C.cs(dict, k)), 1n+U32.to_nat(C.ce(dict, n, k))) == True{} : Bool}, +hE: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +hF2: {Nat.is_lt(U32.to_nat(C.ce(dict, n, k)), 1n+Nat.add(U32.to_nat(dict), U32.to_nat(n))) == True{} : Bool}, +Dp: Nat, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(Dp)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Q)) == True{} : Bool}:
  +I = U32.to_nat((C.cb(dict, k) >> 2n : U32))
  +NW = U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32))
  +E = U32.to_nat(C.ce(dict, n, k))
  +c = CK.c(dict, k)
  +V = Nat.add(Pk.q4(Nat.add(Nat.sub(E, Nat.double(Nat.double(c))), 3n)), 3n)
  +LW = Gm.G.kW(dict, k, n, Gm.G.kY(dict, k, n, Gm.G.LXk(dict, k, n, hF1, hF3, hE)))
  +V3 = Nat.add(Pk.q4(Nat.add(Nat.sub(E, Nat.double(Nat.double(c))), U32.to_nat(3))), U32.to_nat(3))
  +eV = CK.b3(Nat.sub(E, Nat.double(Nat.double(c))))
  +eSum = Equal.trans(Nat, Nat.add(I, NW), Nat.add(c, NW), Nat.add(c, V), Equal.cong(Nat, Nat, z => Nat.add(z, NW), I, c, CK.eI(dict, k)), Equal.cong(Nat, Nat, z => Nat.add(c, z), NW, V, Equal.trans(Nat, NW, V3, V, CK.eN(dict, k, n, hF1, hF3, hE), eV)))
  +h1 = C2.le.rw(Nat.add(I, NW), Nat.add(c, V), Arr.AR.P2(Dp), eSum, ARI(c, E, Nat.add(U32.to_nat(dict), U32.to_nat(n)), Arr.AR.P2(Dp), CK.hle(dict, k, n, hF1, hF3, hE), hF2, hB))
  Arr.BP.and.mk(Nat.is_lt(Nat.add(I, NW), 1n+Arr.AR.P2(Dp)), Nat.is_lt(Nat.add(U32.to_nat(0), NW), 1n+Q), h1, C2.condB.g(NW, Arr.AR.P2(17n), Q, eQ, LW))

# The chunks of n != 0 bytes
# --------------------------

# chunks k, k - 1, .., 0 of a batch: every copy in bounds at depth Dp
def OKI.D(p: Nat, +k: U32, +dict: U32, +n: U32, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Dp: Nat, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}, +hk: {U32.to_nat(k) == p : Nat}, +hS: {Nat.is_lt(Nat.mul(U32.to_nat(k), U32.to_nat(253952)), U32.to_nat(n)) == True{} : Bool}) -> {C.okD(1n+p, k, dict, n, Dp, Q) == True{} : Bool}:
  match p:
    case 0n:
      +A = Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(Dp)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Q))
      +hA = CHK.D(dict, k, n, Bk.F1(dict, k, n, hS, hDN), Bk.F3(dict, k, n, hS, hDN), Bk.E24(dict, k, n, hS, hDN), Bk.F2(dict, k, n, hS, hDN), Dp, hB, Q, eQ)
      Equal.trans(Bool, C.okD(1n+0n, k, dict, n, Dp, Q), Bool.and(A, C.okD(0n, (k - 1 : U32), dict, n, Dp, Q)), True{}, Bc.okD.s(0n, k, dict, n, Dp, Q),
        Arr.BP.and.mk(A, C.okD(0n, (k - 1 : U32), dict, n, Dp, Q), hA, Bc.okD.z((k - 1 : U32), dict, n, Dp, Q)))
    case 1n+(+q):
      +A = Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(dict, k) >> 2n : U32)), U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(Dp)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(dict, n, k) - C.cb(dict, k) + 3) >> 2n) + 3 : U32))), 1n+Q))
      +hA = CHK.D(dict, k, n, Bk.F1(dict, k, n, hS, hDN), Bk.F3(dict, k, n, hS, hDN), Bk.E24(dict, k, n, hS, hDN), Bk.F2(dict, k, n, hS, hDN), Dp, hB, Q, eQ)
      +hk2 = C2.dec1(k, q, hk)
      +h1 = C2.lt.rw(Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), Nat.mul(1n+q, U32.to_nat(253952)), U32.to_nat(n), Equal.sym(Nat, Nat.mul(1n+q, U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), C2.mul.s(q, U32.to_nat(253952))), C2.mlt.rw(1n+q, U32.to_nat(k), U32.to_nat(253952), U32.to_nat(n), Equal.sym(Nat, U32.to_nat(k), 1n+q, hk), hS))
      +h2 = C2.lelt(Nat.mul(q, U32.to_nat(253952)), Nat.add(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), U32.to_nat(n), C2.le.addl(U32.to_nat(253952), Nat.mul(q, U32.to_nat(253952))), h1)
      +hS2 = C2.mlt.rw(U32.to_nat((k - 1 : U32)), q, U32.to_nat(253952), U32.to_nat(n), hk2, h2)
      Equal.trans(Bool, C.okD(1n+(1n+q), k, dict, n, Dp, Q), Bool.and(A, C.okD(1n+q, (k - 1 : U32), dict, n, Dp, Q)), True{}, Bc.okD.s(1n+q, k, dict, n, Dp, Q),
        Arr.BP.and.mk(A, C.okD(1n+q, (k - 1 : U32), dict, n, Dp, Q), hA, OKI.D(q, (k - 1 : U32), dict, n, hDN, Dp, hB, Q, eQ, hk2, hS2)))

# a nonempty batch's chunks, at depth Dp (bchunk's OKT at 23)
def OKT.D(+dict: U32, +n: U32, +hz: {U32.is_eq(n, 0) == False{} : Bool}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Dp: Nat, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {C.okD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), dict, n, Dp, Q) == True{} : Bool}:
  +hN = Bc.hN.d(dict, n, hDN)
  +Qn = U32.to_nat(((n + 253951) / 253952 : U32))
  +P = Nat.sub(Qn, 1n)
  +sp = C2.succ.pred(Qn, C2.OKT.p(n, hz, hN))
  +ec = Equal.trans(Nat, U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), Qn, 1n+P, C.cnt.q(n, hz), sp)
  +hk = C2.dec1(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)), P, ec)
  +hS = C2.mlt.rw(U32.to_nat((D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32)), P, U32.to_nat(253952), U32.to_nat(n), hk, C2.OKT.d(n, hN, P, sp, DM.div.ok((n + 253951 : U32), 253952, C.c.pos(), C.c.big())))
  Equal.trans(Bool, C.okD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), dict, n, Dp, Q), C.okD(1n+P, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), dict, n, Dp, Q), True{},
    Equal.cong(Nat, Bool, m => C.okD(m, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), dict, n, Dp, Q), U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), 1n+P, ec),
    OKI.D(P, (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), dict, n, hDN, Dp, hB, Q, eQ, hk, hS))

# The chunk of n = 0 bytes
# ------------------------

# x + 0 does not wrap
def az(+x: U32) -> {Nat.add(U32.to_nat(x), U32.to_nat(0)) == U32.to_nat(x) : Nat}:
  Arr.C4.Nat.add_zero(U32.to_nat(x))

def add0(+x: U32) -> {U32.to_nat((x + 0 : U32)) == U32.to_nat(x) : Nat}:
  +h = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(x), U32.to_nat(0)), Arr.C4.Nat.up(32n, 1n)), Nat.is_lt(U32.to_nat(x), Arr.C4.Nat.up(32n, 1n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, Arr.C4.Nat.up(32n, 1n)), Nat.add(U32.to_nat(x), U32.to_nat(0)), U32.to_nat(x), az(x)), C.val.lt(x))
  Equal.trans(Nat, U32.to_nat((x + 0 : U32)), Nat.add(U32.to_nat(x), U32.to_nat(0)), U32.to_nat(x), Arr.BP.U.add(x, 0, h), az(x))

def cs0(+dict: U32) -> {U32.to_nat(C.cs(dict, 0)) == U32.to_nat(dict) : Nat}:
  add0(dict)

def ce0(+dict: U32) -> {U32.to_nat(C.ce(dict, 0, 0)) == U32.to_nat(dict) : Nat}:
  Equal.trans(Nat, U32.to_nat((C.cs(dict, 0) + 0 : U32)), U32.to_nat(C.cs(dict, 0)), U32.to_nat(dict), add0(C.cs(dict, 0)), cs0(dict))

# the single chunk of an empty batch
def OKZ0(+dict: U32, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(0)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Dp: Nat, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(0)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {C.okD(1n, 0, dict, 0, Dp, Q) == True{} : Bool}:
  +X = U32.to_nat(dict)
  +X0 = Nat.add(U32.to_nat(dict), U32.to_nat(0))
  +eE = ce0(dict)
  +eS = cs0(dict)
  +hF1 = C2.le.rw(U32.to_nat(C.ce(dict, 0, 0)), X, Nat.add(U32.to_nat(C.cs(dict, 0)), U32.to_nat(253952)), eE, C2.le.rw(X, U32.to_nat(C.cs(dict, 0)), Nat.add(U32.to_nat(C.cs(dict, 0)), U32.to_nat(253952)), Equal.sym(Nat, U32.to_nat(C.cs(dict, 0)), X, eS), C2.le.addr(U32.to_nat(C.cs(dict, 0)), U32.to_nat(253952))))
  +hF3 = C2.le.rw(U32.to_nat(C.cs(dict, 0)), X, U32.to_nat(C.ce(dict, 0, 0)), eS, C2.le.rwr(U32.to_nat(C.ce(dict, 0, 0)), X, X, eE, C2.le.refl(X)))
  +hE = C2.le.rw(U32.to_nat(C.ce(dict, 0, 0)), X, Arr.AR.P2(24n), eE, C2.le.rw(X, X0, Arr.AR.P2(24n), Equal.sym(Nat, X0, X, az(dict)), hDN))
  +hF2 = C2.le.rw(U32.to_nat(C.ce(dict, 0, 0)), X, X0, eE, C2.le.rwr(X0, X, X, az(dict), C2.le.refl(X)))
  +A = Bool.and(Nat.is_lt(Nat.add(U32.to_nat((C.cb(dict, 0) >> 2n : U32)), U32.to_nat((((C.ce(dict, 0, 0) - C.cb(dict, 0) + 3) >> 2n) + 3 : U32))), 1n+Arr.AR.P2(Dp)), Nat.is_lt(Nat.add(U32.to_nat(0), U32.to_nat((((C.ce(dict, 0, 0) - C.cb(dict, 0) + 3) >> 2n) + 3 : U32))), 1n+Q))
  Equal.trans(Bool, C.okD(1n+0n, 0, dict, 0, Dp, Q), Bool.and(A, C.okD(0n, (0 - 1 : U32), dict, 0, Dp, Q)), True{}, Bc.okD.s(0n, 0, dict, 0, Dp, Q),
    Arr.BP.and.mk(A, C.okD(0n, (0 - 1 : U32), dict, 0, Dp, Q), CHK.D(dict, 0, 0, hF1, hF3, hE, hF2, Dp, hB, Q, eQ), Bc.okD.z((0 - 1 : U32), dict, 0, Dp, Q)))

# n = 0 from U32.is_eq(n, 0)
def n0(+n: U32, +hz: {U32.is_eq(n, 0) == True{} : Bool}) -> {n == 0 : U32}:
  +hz2 = Equal.trans(Bool, Cmp.is_eq(Nat.cmp(U32.to_nat(n), 0n)), U32.is_eq(n, 0), True{}, Equal.sym(Bool, U32.is_eq(n, 0), Cmp.is_eq(Nat.cmp(U32.to_nat(n), 0n)), Equal.cong(Cmp, Bool, x => Cmp.is_eq(x), U32.cmp(n, 0), Nat.cmp(U32.to_nat(n), U32.to_nat(0)), Equal.sym(Cmp, Nat.cmp(U32.to_nat(n), U32.to_nat(0)), U32.cmp(n, 0), Arr.BP.U.cmp(n, 0)))), hz)
  Sd.tz(n, C.eq.of.cmp(U32.to_nat(n), 0n, hz2))

def okc(+dict: U32, +n: U32, +Dp: Nat, +Q: Nat) -> Bool:
  C.okD(U32.to_nat(D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32))), (D.pick(U32.is_eq(n, 0), 1, ((n + 253951) / 253952 : U32)) - 1 : U32), dict, n, Dp, Q)

def OKZ(+dict: U32, +n: U32, +hz: {U32.is_eq(n, 0) == True{} : Bool}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Dp: Nat, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {okc(dict, n, Dp, Q) == True{} : Bool}:
  +en = n0(n, hz)
  +hDN0 = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(0)), 1n+Arr.AR.P2(24n)), Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(z)), 1n+Arr.AR.P2(24n)), 0, n, Equal.sym(U32, n, 0, en)), hDN)
  +hB0 = Equal.trans(Bool, Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(0)), 15n), Lk.Bd(Dp)), Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(z)), 15n), Lk.Bd(Dp)), 0, n, Equal.sym(U32, n, 0, en)), hB)
  Equal.trans(Bool, okc(dict, n, Dp, Q), okc(dict, 0, Dp, Q), True{}, Equal.cong(U32, Bool, z => okc(dict, z, Dp, Q), n, 0, en), OKZ0(dict, hDN0, Dp, hB0, Q, eQ))

# Exported: every chunk copy of a batch of dict + n bytes reads below 2^Dp
# and writes below 2^17 (Q), when dict + n <= 2^24 and dict + n + 15 < 4 2^Dp
def OKA(c: Bool, +dict: U32, +n: U32, +hc: {U32.is_eq(n, 0) == c : Bool}, +hDN: {Nat.is_lt(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 1n+Arr.AR.P2(24n)) == True{} : Bool}, +Dp: Nat, +hB: {Nat.is_lt(Nat.add(Nat.add(U32.to_nat(dict), U32.to_nat(n)), 15n), Lk.Bd(Dp)) == True{} : Bool}, +Q: Nat, +eQ: {Arr.AR.P2(17n) == Q : Nat}) -> {okc(dict, n, Dp, Q) == True{} : Bool}:
  match c:
    case True{}:
      OKZ(dict, n, hc, hDN, Dp, hB, Q, eQ)
    case False{}:
      OKT.D(dict, n, hc, hDN, Dp, hB, Q, eQ)
