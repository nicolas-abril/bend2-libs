# L6, the chain walk's reads stay in the input: bloop == True from the
# walk's invariant (proof/lzc.bend's cinv) and a bound on the positions, so
# R.loop and RG apply. See PROOF-PLAN.md (LZ77 layer).
import Base
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ./lzb.bend as Lb
import ./lz77.bend as L
import ./lzc.bend as C
import ./lzg.bend as G
import ../deflate.bend as D
import ../../byte-words/words.bend as Words
import ../../proof-kit/nat.bend as Nt

# Nat glue
# --------

# a read at J <= Z stays in the array
def wbZ(+d: Nat, +J: U32, +Z: Nat, +hJ: {Nat.is_lt(U32.to_nat(J), 1n+Z) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(Z), Arr.AR.P2(d)) == True{} : Bool}) -> {C.wb(d, J) == True{} : Bool}:
  Nt.le.lt(1n+Pk.q4(U32.to_nat(J)), 1n+Pk.q4(Z), Arr.AR.P2(d), L.q4.mono(U32.to_nat(J), Z, hJ), hZ)

def lt.of4(+X: Nat, +c: Nat, +h: {Nat.is_lt(4n+X, c) == True{} : Bool}) -> {Nat.is_lt(X, c) == True{} : Bool}:
  Nt.le.lt(X, 4n+X, c, Nt.le.addl2(4n, X), h)

# X <= 4 + X
def le4(+X: Nat) -> {Nat.is_lt(X, 1n+(4n+X)) == True{} : Bool}:
  Nt.le.addl2(4n, X)

# y - k <= X for y <= k + X
def sub.lek(y: Nat, k: Nat, +X: Nat, h: {Nat.is_lt(y, 1n+Nat.add(k, X)) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(y, k), 1n+X) == True{} : Bool}:
  match y k:
    case 0n k:
      {==}
    case 1n+z 0n:
      h
    case 1n+(+z) 1n+(+j):
      sub.lek(z, j, X, h)

def addl.le(I: Nat, +A: Nat, +M: Nat, h: {Nat.is_lt(A, 1n+M) == True{} : Bool}) -> {Nat.is_lt(Nat.add(I, A), 1n+Nat.add(I, M)) == True{} : Bool}:
  match I:
    case 0n:
      h
    case 1n+(+j):
      addl.le(j, A, M, h)

# k <= x from not (x < k)
def nlt.le(+x: Nat, +k: Nat, +h: {Nat.is_lt(x, k) == False{} : Bool}) -> {Nat.is_lt(k, 1n+x) == True{} : Bool}:
  Arr.BP.le.lt.trans(k, x, 1n+x, h, Nt.lt.self2(x))

# Z = 4 + I + ML bounds the reads; X = I + ML the compare loop's
def hXZ(+d: Nat, +X: Nat, +hZ: {Nat.is_lt(1n+Pk.q4(4n+X), Arr.AR.P2(d)) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.q4(X), Arr.AR.P2(d)) == True{} : Bool}:
  Nt.le.lt(1n+Pk.q4(X), 1n+Pk.q4(4n+X), Arr.AR.P2(d), L.q4.mono(X, 4n+X, le4(X)), hZ)

# b = max(bl, 3) as the code picks it
def pk3.lo(c: Bool, +bl: U32, +ec: {U32.is_lt(bl, 3) == c : Bool}) -> {Nat.is_lt(3n, 1n+U32.to_nat(D.pick(c, 3, bl))) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      nlt.le(U32.to_nat(bl), 3n, Equal.trans(Bool, Nat.is_lt(U32.to_nat(bl), U32.to_nat(3)), U32.is_lt(bl, 3), False{}, L.u.lt(bl, 3), ec))

def pk3.hi(c: Bool, +bl: U32, +ML: Nat, +hb: {Nat.is_lt(U32.to_nat(bl), 5n+ML) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(D.pick(c, 3, bl)), 5n+ML) == True{} : Bool}:
  match c:
    case True{}:
      {==}
    case False{}:
      hb

# Reads
# -----

# the tail read at c - 1 + b - 3, for c - 1 = C1 < I and 3 <= b <= ML + 4
def rdS(+d: Nat, +c: U32, +b: U32, +I: Nat, +ML: Nat, +C1: Nat,
    +ec1: {U32.to_nat((c - 1 : U32)) == C1 : Nat}, +hlt: {Nat.is_lt(C1, I) == True{} : Bool},
    +h3: {Nat.is_lt(3n, 1n+U32.to_nat(b)) == True{} : Bool}, +h5: {Nat.is_lt(U32.to_nat(b), 5n+ML) == True{} : Bool},
    +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, ML)), Arr.AR.P2(d)) == True{} : Bool}) -> {C.wb(d, (c - 1 + b - 3 : U32)) == True{} : Bool}:
  +B = U32.to_nat(b)
  +X = Nat.add(I, ML)
  +P = Arr.AR.P2(d)
  +DD = Nat.double(Nat.double(P))
  +s0 = Nt.lt.add2(C1, I, B, 4n+ML, hlt, h5)
  +s1 = Equal.trans(Bool, Nat.is_lt(Nat.add(C1, B), 4n+X), Nat.is_lt(Nat.add(C1, B), Nat.add(I, 4n+ML)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(C1, B), z), 4n+X, Nat.add(I, 4n+ML), Equal.sym(Nat, Nat.add(I, 4n+ML), 4n+X, Lb.add4(I, ML))), s0)
  +hX = hXZ(d, X, hZ)
  +s2 = L.lt.trans(Nat.add(C1, B), 4n+X, DD, s1, L.qb(X, P, hX))
  +ub = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat((c - 1 : U32)), B), DD), Nat.is_lt(Nat.add(C1, B), DD), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, B), DD), U32.to_nat((c - 1 : U32)), C1, ec1), s2)
  +ea = Equal.trans(Nat, U32.to_nat((c - 1 + b : U32)), Nat.add(U32.to_nat((c - 1 : U32)), B), Nat.add(C1, B), L.uadd((c - 1 : U32), b, DD, ub, L.Bd.lt(d, h2)), Equal.cong(Nat, Nat, z => Nat.add(z, B), U32.to_nat((c - 1 : U32)), C1, ec1))
  +g3 = Nt.le.lt(3n, B, 1n+Nat.add(C1, B), h3, Nt.le.addl2(C1, B))
  +ge = Equal.trans(Bool, Nat.is_lt(U32.to_nat((c - 1 + b : U32)), U32.to_nat(3)), Nat.is_lt(Nat.add(C1, B), 3n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 3n), U32.to_nat((c - 1 + b : U32)), Nat.add(C1, B), ea), Arr.BP.lt.succ.flip(3n, Nat.add(C1, B), g3))
  +es = Equal.trans(Nat, U32.to_nat((c - 1 + b - 3 : U32)), Nat.sub(U32.to_nat((c - 1 + b : U32)), U32.to_nat(3)), Nat.sub(Nat.add(C1, B), 3n), Arr.BP.U.sub((c - 1 + b : U32), 3, ge), Equal.cong(Nat, Nat, z => Nat.sub(z, 3n), U32.to_nat((c - 1 + b : U32)), Nat.add(C1, B), ea))
  +hj = sub.lek(Nat.add(C1, B), 3n, X, s1)
  +hJ = Equal.trans(Bool, Nat.is_lt(U32.to_nat((c - 1 + b - 3 : U32)), 1n+X), Nat.is_lt(Nat.sub(Nat.add(C1, B), 3n), 1n+X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+X), U32.to_nat((c - 1 + b - 3 : U32)), Nat.sub(Nat.add(C1, B), 3n), es), hj)
  wbZ(d, (c - 1 + b - 3 : U32), 4n+X, Nt.le.lt(U32.to_nat((c - 1 + b - 3 : U32)), X, 1n+(4n+X), hJ, le4(X)), hZ)

# the head read at c - 1 = C1 < I
def rdC(+d: Nat, +c: U32, +I: Nat, +ML: Nat, +C1: Nat, +ec1: {U32.to_nat((c - 1 : U32)) == C1 : Nat}, +hlt: {Nat.is_lt(C1, I) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, ML)), Arr.AR.P2(d)) == True{} : Bool}) -> {C.wb(d, (c - 1 : U32)) == True{} : Bool}:
  +X = Nat.add(I, ML)
  +hI = Nt.le.lt(I, X, 1n+(4n+X), L.le.add(I, ML), le4(X))
  +h1 = L.lt.trans(C1, I, 1n+(4n+X), hlt, hI)
  +hJ = Equal.trans(Bool, Nat.is_lt(U32.to_nat((c - 1 : U32)), 1n+(4n+X)), Nat.is_lt(C1, 1n+(4n+X)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+(4n+X)), U32.to_nat((c - 1 : U32)), C1, ec1), h1)
  wbZ(d, (c - 1 : U32), 4n+X, hJ, hZ)

# the new tail's read at i + l - 3, for 4 <= l <= ML
def rdU(+d: Nat, +i: U32, +l: U32, +I: Nat, +ML: Nat, +hI: {U32.to_nat(i) == I : Nat}, +h4: {Nat.is_lt(4n, 1n+U32.to_nat(l)) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(l), 1n+ML) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, ML)), Arr.AR.P2(d)) == True{} : Bool}) -> {C.wb(d, (i + l - 3 : U32)) == True{} : Bool}:
  +A = U32.to_nat(l)
  +X = Nat.add(I, ML)
  +P = Arr.AR.P2(d)
  +DD = Nat.double(Nat.double(P))
  +hIL = addl.le(I, A, ML, hl)
  +hX = hXZ(d, X, hZ)
  +s2 = Nt.le.lt(Nat.add(I, A), X, DD, hIL, lt.of4(X, DD, L.qb(X, P, hX)))
  +ub = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(i), A), DD), Nat.is_lt(Nat.add(I, A), DD), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, A), DD), U32.to_nat(i), I, hI), s2)
  +ea = Equal.trans(Nat, U32.to_nat((i + l : U32)), Nat.add(U32.to_nat(i), A), Nat.add(I, A), L.uadd(i, l, DD, ub, L.Bd.lt(d, h2)), Equal.cong(Nat, Nat, z => Nat.add(z, A), U32.to_nat(i), I, hI))
  +g3 = Nt.le.lt(3n, A, 1n+Nat.add(I, A), L.lt.pred(3n, 1n+A, h4), Nt.le.addl2(I, A))
  +ge = Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + l : U32)), U32.to_nat(3)), Nat.is_lt(Nat.add(I, A), 3n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 3n), U32.to_nat((i + l : U32)), Nat.add(I, A), ea), Arr.BP.lt.succ.flip(3n, Nat.add(I, A), g3))
  +es = Equal.trans(Nat, U32.to_nat((i + l - 3 : U32)), Nat.sub(U32.to_nat((i + l : U32)), U32.to_nat(3)), Nat.sub(Nat.add(I, A), 3n), Arr.BP.U.sub((i + l : U32), 3, ge), Equal.cong(Nat, Nat, z => Nat.sub(z, 3n), U32.to_nat((i + l : U32)), Nat.add(I, A), ea))
  +hj = Nt.le.lt(Nat.sub(Nat.add(I, A), 3n), Nat.add(I, A), 1n+X, C.sub.le(3n, Nat.add(I, A)), hIL)
  +hJ = Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + l - 3 : U32)), 1n+X), Nat.is_lt(Nat.sub(Nat.add(I, A), 3n), 1n+X), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+X), U32.to_nat((i + l - 3 : U32)), Nat.sub(Nat.add(I, A), 3n), es), hj)
  wbZ(d, (i + l - 3 : U32), 4n+X, Nt.le.lt(U32.to_nat((i + l - 3 : U32)), X, 1n+(4n+X), hJ, le4(X)), hZ)

# The compare loop never shrinks the length
# -----------------------------------------

def gpick(g: Bool, +ml: U32, +len2: U32, +Lo: Nat, +hm: {Nat.is_lt(Lo, 1n+U32.to_nat(ml)) == True{} : Bool}, +hl: {Nat.is_lt(Lo, 1n+U32.to_nat(len2)) == True{} : Bool}) -> {Nat.is_lt(Lo, 1n+U32.to_nat(D.pick(g, ml, len2))) == True{} : Bool}:
  match g:
    case True{}:
      hm
    case False{}:
      hl

# Lo <= len stays Lo <= the length mw_loop ends with
def MGE(fuel: Nat, +d: Nat, +t: Arr.D.BT, +S1: Nat, +S2: Nat, +a: U32, +b: U32, +len: U32, more: Bool, +ml: U32,
    +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hX: {Nat.is_lt(1n+Pk.q4(Nat.add(U32.to_nat(ml), S1)), Arr.AR.P2(d)) == True{} : Bool},
    +hY: {Nat.is_lt(1n+Pk.q4(Nat.add(U32.to_nat(ml), S2)), Arr.AR.P2(d)) == True{} : Bool},
    +hi: {L.Inv(more, d, t, S1, S2, a, b, len, ml) == True{} : Bool},
    +Lo: Nat, +hlo: {Nat.is_lt(Lo, 1n+U32.to_nat(len)) == True{} : Bool}) -> {Nat.is_lt(Lo, 1n+U32.to_nat(L.mwm(fuel, d, t, a, b, len, more, ml))) == True{} : Bool}:
  match fuel more:
    case 0n more:
      hlo
    case 1n+p False{}:
      hlo
    case 1n+(+p) True{}:
      +L = U32.to_nat(len)
      +M = U32.to_nat(ml)
      +A0 = U32.to_nat(a)
      +B0 = U32.to_nat(b)
      +PQ = Bool.and(Nat.is_eq(A0, Nat.add(L, S1)), Nat.is_eq(B0, Nat.add(L, S2)))
      +T = Bool.and(Nat.is_lt(L, M), PQ)
      +hE = Arr.BP.and.l(L.eqrun(L, d, t, S1, S2), T, hi)
      +hT = Arr.BP.and.r(L.eqrun(L, d, t, S1, S2), T, hi)
      +hL = Arr.BP.and.l(Nat.is_lt(L, M), PQ, hT)
      +hP = Arr.BP.and.r(Nat.is_lt(L, M), PQ, hT)
      +pa = Pk.eq.true(A0, Nat.add(L, S1), Arr.BP.and.l(Nat.is_eq(A0, Nat.add(L, S1)), Nat.is_eq(B0, Nat.add(L, S2)), hP))
      +pb = Pk.eq.true(B0, Nat.add(L, S2), Arr.BP.and.r(Nat.is_eq(A0, Nat.add(L, S1)), Nat.is_eq(B0, Nat.add(L, S2)), hP))
      +x = U32.xor(L.V4(d, t, A0), L.V4(d, t, B0))
      +KU = (U32.from_nat(U32.ctz(x)) >> 3n : U32)
      +len2 = (len + (U32.from_nat(U32.ctz(x)) >> 3n) : U32)
      +K = L.Kab(d, t, A0, B0)
      +ek = L.kstep(d, t, A0, B0)
      +N2 = Nat.add(L, K)
      +DD = Nat.double(Nat.double(Arr.AR.P2(d)))
      +x1a = Nt.lt.add2(L, M, K, 4n, hL, L.kab.le(d, t, A0, B0))
      +x1 = Equal.trans(Bool, Nat.is_lt(Nat.add(L, K), 4n+M), Nat.is_lt(Nat.add(L, K), Nat.add(M, 4n)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, K), z), 4n+M, Nat.add(M, 4n), Equal.sym(Nat, Nat.add(M, 4n), 4n+M, L.add4z(M))), x1a)
      +x2 = Nt.le.lt(4n+M, 4n+Nat.add(M, S1), DD, L.le.add(M, S1), L.qb(Nat.add(M, S1), Arr.AR.P2(d), hX))
      +hbK = L.lt.trans(Nat.add(L, K), 4n+M, DD, x1, x2)
      +hb = Equal.trans(Bool, Nat.is_lt(Nat.add(L, U32.to_nat(KU)), DD), Nat.is_lt(Nat.add(L, K), DD), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(L, z), DD), U32.to_nat(KU), K, ek), hbK)
      +en2 = Equal.trans(Nat, U32.to_nat(len2), Nat.add(L, U32.to_nat(KU)), N2, L.uadd(len, KU, DD, hb, L.Bd.lt(d, h2)), Equal.cong(Nat, Nat, z => Nat.add(L, z), U32.to_nat(KU), K, ek))
      +q1 = Equal.cong(Nat, Bool, z => L.eqrun(K, d, t, z, Nat.add(L, S2)), Nat.add(L, S1), A0, Equal.sym(Nat, A0, Nat.add(L, S1), pa))
      +q2 = Equal.cong(Nat, Bool, z => L.eqrun(K, d, t, A0, z), Nat.add(L, S2), B0, Equal.sym(Nat, B0, Nat.add(L, S2), pb))
      +ekr = Equal.trans(Bool, L.eqrun(K, d, t, Nat.add(L, S1), Nat.add(L, S2)), L.eqrun(K, d, t, A0, Nat.add(L, S2)), True{}, q1, Equal.trans(Bool, L.eqrun(K, d, t, A0, Nat.add(L, S2)), L.eqrun(K, d, t, A0, B0), True{}, q2, L.kab.eq(d, t, A0, B0)))
      +E2 = Equal.trans(Bool, L.eqrun(N2, d, t, S1, S2), Bool.and(L.eqrun(L, d, t, S1, S2), L.eqrun(K, d, t, Nat.add(L, S1), Nat.add(L, S2))), True{}, L.eqapp(L, K, d, t, S1, S2), Arr.BP.and.mk(L.eqrun(L, d, t, S1, S2), L.eqrun(K, d, t, Nat.add(L, S1), Nat.add(L, S2)), hE, ekr))
      +m = Bool.and(U32.is_eq(x, 0), U32.is_lt(len2, ml))
      +g = U32.is_gt(len2, ml)
      +ni = L.NI(d, t, S1, S2, a, b, ml, x, len2, L, N2, hL, pa, pb, en2, E2, e => L.K4(x, K, L, ek, e), h2, hX, hY, m, {==}, g, {==})
      +hm = Nt.le.lt(Lo, L, 1n+M, hlo, Nt.lt.succ(L, M, hL))
      +hl0 = Nt.le.lt(Lo, L, 1n+N2, hlo, L.le.add(L, K))
      +hl = Equal.trans(Bool, Nat.is_lt(Lo, 1n+U32.to_nat(len2)), Nat.is_lt(Lo, 1n+N2), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Lo, 1n+z), U32.to_nat(len2), N2, en2), hl0)
      MGE(p, d, t, S1, S2, (a + 4 : U32), (b + 4 : U32), D.pick(g, ml, len2), m, ml, h2, hX, hY, ni, Lo, gpick(g, ml, len2, Lo, hm, hl))

# The walk's reads
# ----------------

# a candidate whose head agrees: the compare loop ends Good with a length >= 4
def VG(+d: Nat, +t: Arr.D.BT, +i: U32, +c: U32, +first: U32, +maxlen: U32, +I: Nat, +C1: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +hc: {U32.to_nat(c) == 1n+C1 : Nat}, +hlt: {Nat.is_lt(C1, I) == True{} : Bool},
    +hf: {first == L.V4(d, t, I) : U32}, +hok: {U32.is_eq(L.V4(d, t, U32.to_nat((c - 1 : U32))), first) == True{} : Bool},
    +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hX: {Nat.is_lt(1n+Pk.q4(Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool}) -> {Bool.and(L.Good(64n, d, t, I, C1, (i + 4 : U32), (c + 3 : U32), 4, U32.is_gt(maxlen, 4), maxlen), Nat.is_lt(4n, 1n+U32.to_nat(L.mwm(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, U32.is_gt(maxlen, 4), maxlen)))) == True{} : Bool}:
  +ML = U32.to_nat(maxlen)
  +P = Arr.AR.P2(d)
  +B = Nat.double(Nat.double(P))
  +ec1 = Equal.trans(Nat, U32.to_nat((c - 1 : U32)), Nat.sub(U32.to_nat(c), U32.to_nat(1)), C1,
    Arr.BP.U.sub(c, 1, Equal.trans(Bool, Nat.is_lt(U32.to_nat(c), U32.to_nat(1)), Nat.is_lt(1n+C1, 1n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(1)), U32.to_nat(c), 1n+C1, hc), Arr.V.Lt.no0(C1))),
    Equal.trans(Nat, Nat.sub(U32.to_nat(c), U32.to_nat(1)), Nat.sub(C1, 0n), C1, Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(1)), U32.to_nat(c), 1n+C1, hc), C.sub0(C1)))
  +v1 = L.ueq(L.V4(d, t, U32.to_nat((c - 1 : U32))), first, hok)
  +v2 = Equal.trans(U32, L.V4(d, t, C1), L.V4(d, t, U32.to_nat((c - 1 : U32))), L.V4(d, t, I), Equal.cong(Nat, U32, z => L.V4(d, t, z), C1, U32.to_nat((c - 1 : U32)), Equal.sym(Nat, U32.to_nat((c - 1 : U32)), C1, ec1)), Equal.trans(U32, L.V4(d, t, U32.to_nat((c - 1 : U32))), first, L.V4(d, t, I), v1, hf))
  +e4 = L.v4.eq(d, t, I, C1, Equal.sym(U32, L.V4(d, t, C1), L.V4(d, t, I), v2))
  +hXc = Equal.trans(Bool, Nat.is_lt(1n+Pk.q4(Nat.add(ML, I)), P), Nat.is_lt(1n+Pk.q4(Nat.add(I, ML)), P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+Pk.q4(z), P), Nat.add(ML, I), Nat.add(I, ML), Arr.C4.Nat.add_comm(ML, I)), hX)
  +hY0 = L.pos.r(d, C1, I, ML, hlt, hX)
  +hY = Equal.trans(Bool, Nat.is_lt(1n+Pk.q4(Nat.add(ML, C1)), P), Nat.is_lt(1n+Pk.q4(Nat.add(C1, ML)), P), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(1n+Pk.q4(z), P), Nat.add(ML, C1), Nat.add(C1, ML), Arr.C4.Nat.add_comm(ML, C1)), hY0)
  +q = L.qb(Nat.add(I, ML), P, hX)
  +hbI = Nt.le.lt(Nat.add(I, 4n), 4n+Nat.add(I, ML), B, C.le.i4(I, ML), q)
  +hbC = Nt.le.lt(Nat.add(1n+C1, 3n), 4n+Nat.add(I, ML), B, C.le.c4(C1, I, ML, hlt), q)
  +more = U32.is_gt(maxlen, 4)
  +hi = C.INV0(more, maxlen, {==}, d, t, i, c, I, C1, hI, hc, e4, hm, h2, hbI, hbC)
  Arr.BP.and.mk(L.Good(64n, d, t, I, C1, (i + 4 : U32), (c + 3 : U32), 4, more, maxlen), Nat.is_lt(4n, 1n+U32.to_nat(L.mwm(64n, d, t, (i + 4 : U32), (c + 3 : U32), 4, more, maxlen))),
    L.MWS(64n, d, t, I, C1, (i + 4 : U32), (c + 3 : U32), 4, more, maxlen, h2, hXc, hY, hi),
    MGE(64n, d, t, I, C1, (i + 4 : U32), (c + 3 : U32), 4, more, maxlen, h2, hXc, hY, hi, 4n, {==}))

def BU(+d: Nat, +i: U32, +l: U32, +I: Nat, +ML: Nat, better: Bool, +hI: {U32.to_nat(i) == I : Nat}, +h4: {Nat.is_lt(4n, 1n+U32.to_nat(l)) == True{} : Bool}, +hl: {Nat.is_lt(U32.to_nat(l), 1n+ML) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, ML)), Arr.AR.P2(d)) == True{} : Bool}) -> {C.bupd(d, i, l, better) == True{} : Bool}:
  match better:
    case True{}:
      rdU(d, i, l, I, ML, hI, h4, hl, h2, hZ)
    case False{}:
      {==}

# a live candidate's facts: c = 1 + C1 with C1 < I, within the window
def c.ne(+I: Nat, +i: U32, +c: U32, +hc: {C.cok(I, i, c) == True{} : Bool}) -> {U32.is_ne(c, 0) == True{} : Bool}:
  Arr.BP.and.l(U32.is_ne(c, 0), Bool.and(U32.is_le((i - (c - 1) : U32), 32768), Nat.is_lt(U32.to_nat(c), 1n+I)), hc)

def c.le(+I: Nat, +i: U32, +c: U32, +hc: {C.cok(I, i, c) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(c), 1n+I) == True{} : Bool}:
  Arr.BP.and.r(U32.is_le((i - (c - 1) : U32), 32768), Nat.is_lt(U32.to_nat(c), 1n+I), Arr.BP.and.r(U32.is_ne(c, 0), Bool.and(U32.is_le((i - (c - 1) : U32), 32768), Nat.is_lt(U32.to_nat(c), 1n+I)), hc))

def c.lt(+I: Nat, +i: U32, +c: U32, +hc: {C.cok(I, i, c) == True{} : Bool}) -> {Nat.is_lt(Nat.sub(U32.to_nat(c), 1n), I) == True{} : Bool}:
  +C1 = Nat.sub(U32.to_nat(c), 1n)
  +hc1 = C.nzs(c, c.ne(I, i, c, hc))
  Equal.trans(Bool, Nat.is_lt(1n+C1, 1n+I), Nat.is_lt(U32.to_nat(c), 1n+I), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+I), 1n+C1, U32.to_nat(c), Equal.sym(Nat, U32.to_nat(c), 1n+C1, hc1)), c.le(I, i, c, hc))

def BE(+d: Nat, +t: Arr.D.BT, +I: Nat, +first: U32, +bl: U32, +c: U32, +i: U32, +maxlen: U32, ok: Bool, +eok: {U32.is_eq(L.V4(d, t, U32.to_nat((c - 1 : U32))), first) == ok : Bool},
    +hI: {U32.to_nat(i) == I : Nat}, +hc: {C.cok(I, i, c) == True{} : Bool}, +hf: {first == L.V4(d, t, I) : U32}, +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool}) -> {C.bext(d, t, bl, c, i, maxlen, ok) == True{} : Bool}:
  match ok:
    case False{}:
      {==}
    case True{}:
      +ML = U32.to_nat(maxlen)
      +C1 = Nat.sub(U32.to_nat(c), 1n)
      +more = U32.is_gt(maxlen, 4)
      +a = (i + 4 : U32)
      +b = (c + 3 : U32)
      +l = L.mwm(64n, d, t, a, b, 4, more, maxlen)
      +rbv = L.rb(64n, d, t, a, b, 4, more, maxlen, Arr.AR.P2(d))
      +vg = VG(d, t, i, c, first, maxlen, I, C1, hI, C.nzs(c, c.ne(I, i, c, hc)), c.lt(I, i, c, hc), hf, eok, hm, h2, hXZ(d, Nat.add(I, ML), hZ))
      +gd = Arr.BP.and.l(L.Good(64n, d, t, I, C1, a, b, 4, more, maxlen), Nat.is_lt(4n, 1n+U32.to_nat(l)), vg)
      +h4 = Arr.BP.and.r(L.Good(64n, d, t, I, C1, a, b, 4, more, maxlen), Nat.is_lt(4n, 1n+U32.to_nat(l)), vg)
      +g2 = Arr.BP.and.r(L.eqrun(U32.to_nat(l), d, t, I, C1), Bool.and(Nat.is_lt(U32.to_nat(l), 1n+ML), rbv), gd)
      +lm = Arr.BP.and.l(Nat.is_lt(U32.to_nat(l), 1n+ML), rbv, g2)
      +hr = Arr.BP.and.r(Nat.is_lt(U32.to_nat(l), 1n+ML), rbv, g2)
      Arr.BP.and.mk(rbv, C.bupd(d, i, l, U32.is_gt(l, bl)), hr, BU(d, i, l, I, ML, U32.is_gt(l, bl), hI, h4, lm, h2, hZ))

def BT(+d: Nat, +t: Arr.D.BT, +I: Nat, +first: U32, +bl: U32, +c: U32, +i: U32, +maxlen: U32, same: Bool,
    +hI: {U32.to_nat(i) == I : Nat}, +hc: {C.cok(I, i, c) == True{} : Bool}, +hf: {first == L.V4(d, t, I) : U32}, +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool}) -> {C.btq(d, t, first, bl, c, i, maxlen, same) == True{} : Bool}:
  match same:
    case False{}:
      {==}
    case True{}:
      +ok = U32.is_eq(L.V4(d, t, U32.to_nat((c - 1 : U32))), first)
      +C1 = Nat.sub(U32.to_nat(c), 1n)
      +ec1 = G.sub1(c, c.ne(I, i, c, hc))
      Arr.BP.and.mk(C.wb(d, (c - 1 : U32)), C.bext(d, t, bl, c, i, maxlen, ok), rdC(d, c, I, U32.to_nat(maxlen), C1, ec1, c.lt(I, i, c, hc), hZ),
        BE(d, t, I, first, bl, c, i, maxlen, ok, {==}, hI, hc, hf, hm, h2, hZ))

# the kept length is at most ML + 4 (b0 itself, or a valid match)
def kb(e: Bool, +d: Nat, +t: Arr.D.BT, +I: Nat, +ML: Nat, +b0: U32, +bl: U32, +bd: U32, +ee: {U32.is_eq(bl, b0) == e : Bool}, +hb0: {Nat.is_lt(U32.to_nat(b0), 5n+ML) == True{} : Bool}, +hk: {Bool.or(e, Bool.and(U32.is_gt(bl, b0), C.valid(d, t, I, ML, bl, bd))) == True{} : Bool}) -> {Nat.is_lt(U32.to_nat(bl), 5n+ML) == True{} : Bool}:
  match e:
    case True{}:
      Equal.trans(Bool, Nat.is_lt(U32.to_nat(bl), 5n+ML), Nat.is_lt(U32.to_nat(b0), 5n+ML), True{}, Equal.cong(U32, Bool, z => Nat.is_lt(U32.to_nat(z), 5n+ML), bl, b0, L.ueq(bl, b0, ee)), hb0)
    case False{}:
      +BD = U32.to_nat(bd)
      +BL = U32.to_nat(bl)
      +v = Arr.BP.and.r(U32.is_gt(bl, b0), C.valid(d, t, I, ML, bl, bd), hk)
      +v1 = Arr.BP.and.r(Nat.is_lt(0n, BD), Bool.and(U32.is_le(bd, 32768), Bool.and(Nat.is_lt(BD, 1n+I), Bool.and(Nat.is_lt(BL, 1n+ML), L.eqrun(BL, d, t, I, Nat.sub(I, BD))))), v)
      +v2 = Arr.BP.and.r(U32.is_le(bd, 32768), Bool.and(Nat.is_lt(BD, 1n+I), Bool.and(Nat.is_lt(BL, 1n+ML), L.eqrun(BL, d, t, I, Nat.sub(I, BD)))), v1)
      +v3 = Arr.BP.and.r(Nat.is_lt(BD, 1n+I), Bool.and(Nat.is_lt(BL, 1n+ML), L.eqrun(BL, d, t, I, Nat.sub(I, BD))), v2)
      +lm = Arr.BP.and.l(Nat.is_lt(BL, 1n+ML), L.eqrun(BL, d, t, I, Nat.sub(I, BD)), v3)
      Nt.le.lt(BL, ML, 5n+ML, lm, Nt.le.addl2(4n, ML))

def BS(+d: Nat, +t: Arr.D.BT, +I: Nat, +b0: U32, +first: U32, +bl: U32, +bd: U32, +tail: U32, +c: U32, +i: U32, +maxlen: U32,
    +hI: {U32.to_nat(i) == I : Nat}, +hk: {C.keep(d, t, I, U32.to_nat(maxlen), b0, bl, bd) == True{} : Bool}, +hc: {C.cok(I, i, c) == True{} : Bool}, +hf: {first == L.V4(d, t, I) : U32}, +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool}, +hb0: {Nat.is_lt(U32.to_nat(b0), 5n+U32.to_nat(maxlen)) == True{} : Bool}) -> {C.bstep(d, t, first, bl, tail, c, i, maxlen) == True{} : Bool}:
  +ML = U32.to_nat(maxlen)
  +b = D.pick(U32.is_lt(bl, 3), 3, bl)
  +J = (c - 1 + b - 3 : U32)
  +C1 = Nat.sub(U32.to_nat(c), 1n)
  +ec1 = G.sub1(c, c.ne(I, i, c, hc))
  +hbl = kb(U32.is_eq(bl, b0), d, t, I, ML, b0, bl, bd, {==}, hb0, hk)
  +w1 = rdS(d, c, b, I, ML, C1, ec1, c.lt(I, i, c, hc), pk3.lo(U32.is_lt(bl, 3), bl, {==}), pk3.hi(U32.is_lt(bl, 3), bl, ML, hbl), h2, hZ)
  Arr.BP.and.mk(C.wb(d, J), C.btq(d, t, first, bl, c, i, maxlen, U32.is_eq(L.V4(d, t, U32.to_nat(J)), tail)), w1,
    BT(d, t, I, first, bl, c, i, maxlen, U32.is_eq(L.V4(d, t, U32.to_nat(J)), tail), hI, hc, hf, hm, h2, hZ))

# Every read of the walk stays in the input
def BLP(fuel: Nat, +d: Nat, +t: Arr.D.BT, +tp: Arr.D.BT, +first: U32, +r: C.ChR, +i: U32, +maxlen: U32, +nice: U32, +left: U32, +I: Nat, +b0: U32,
    +hI: {U32.to_nat(i) == I : Nat}, +ht: {C.tle(I, tp) == True{} : Bool}, +hf: {first == L.V4(d, t, I) : U32}, +hm: {Nat.is_lt(3n, U32.to_nat(maxlen)) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, U32.to_nat(maxlen))), Arr.AR.P2(d)) == True{} : Bool}, +hb0: {Nat.is_lt(U32.to_nat(b0), 5n+U32.to_nat(maxlen)) == True{} : Bool},
    +hr: {C.cinv(d, t, I, U32.to_nat(maxlen), b0, i, r) == True{} : Bool}) -> {C.bloop(fuel, d, t, tp, first, r, i, maxlen, nice, left) == True{} : Bool}:
  match fuel r:
    case 0n r:
      {==}
    case 1n+(+p) C.ChR{+bl, +bd, +tail, +cand, more}:
      match more:
        case False{}:
          {==}
        case True{}:
          +ML = U32.to_nat(maxlen)
          +hk = Arr.BP.and.l(C.keep(d, t, I, ML, b0, bl, bd), C.cok(I, i, cand), hr)
          +hc = Arr.BP.and.r(C.keep(d, t, I, ML, b0, bl, bd), C.cok(I, i, cand), hr)
          +nx = C.mstep(d, t, tp, first, bl, bd, tail, cand, i, maxlen, nice, left)
          +s1 = C.SS(d, t, I, b0, tp, first, bl, bd, tail, cand, i, maxlen, nice, left, hI, hk, hc, ht, hf, hm, h2, hXZ(d, Nat.add(I, ML), hZ))
          Arr.BP.and.mk(C.bstep(d, t, first, bl, tail, cand, i, maxlen), C.bloop(p, d, t, tp, first, nx, i, maxlen, nice, (left - 1 : U32)),
            BS(d, t, I, b0, first, bl, bd, tail, cand, i, maxlen, hI, hk, hc, hf, hm, h2, hZ, hb0),
            BLP(p, d, t, tp, first, nx, i, maxlen, nice, (left - 1 : U32), I, b0, hI, ht, hf, hm, h2, hZ, hb0, s1))

# The chain's entry
# -----------------

# the starting tail's read at i + b - 3, for 3 <= b <= ML + 4
def rdI(+d: Nat, +i: U32, +b: U32, +I: Nat, +ML: Nat, +hI: {U32.to_nat(i) == I : Nat}, +h3: {Nat.is_lt(3n, 1n+U32.to_nat(b)) == True{} : Bool}, +h5: {Nat.is_lt(U32.to_nat(b), 5n+ML) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, ML)), Arr.AR.P2(d)) == True{} : Bool}) -> {C.wb(d, (i + b - 3 : U32)) == True{} : Bool}:
  +B = U32.to_nat(b)
  +X = Nat.add(I, ML)
  +P = Arr.AR.P2(d)
  +DD = Nat.double(Nat.double(P))
  +hIB0 = addl.le(I, B, 4n+ML, h5)
  +hIB = Equal.trans(Bool, Nat.is_lt(Nat.add(I, B), 1n+(4n+X)), Nat.is_lt(Nat.add(I, B), 1n+Nat.add(I, 4n+ML)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(I, B), 1n+z), (4n+X), Nat.add(I, 4n+ML), Equal.sym(Nat, Nat.add(I, 4n+ML), (4n+X), Lb.add4(I, ML))), hIB0)
  +s2 = Nt.le.lt(Nat.add(I, B), (4n+X), DD, hIB, lt.of4((4n+X), DD, L.qb((4n+X), P, hZ)))
  +ub = Equal.trans(Bool, Nat.is_lt(Nat.add(U32.to_nat(i), B), DD), Nat.is_lt(Nat.add(I, B), DD), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(z, B), DD), U32.to_nat(i), I, hI), s2)
  +ea = Equal.trans(Nat, U32.to_nat((i + b : U32)), Nat.add(U32.to_nat(i), B), Nat.add(I, B), L.uadd(i, b, DD, ub, L.Bd.lt(d, h2)), Equal.cong(Nat, Nat, z => Nat.add(z, B), U32.to_nat(i), I, hI))
  +g3 = Nt.le.lt(3n, B, 1n+Nat.add(I, B), h3, Nt.le.addl2(I, B))
  +ge = Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + b : U32)), U32.to_nat(3)), Nat.is_lt(Nat.add(I, B), 3n), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 3n), U32.to_nat((i + b : U32)), Nat.add(I, B), ea), Arr.BP.lt.succ.flip(3n, Nat.add(I, B), g3))
  +es = Equal.trans(Nat, U32.to_nat((i + b - 3 : U32)), Nat.sub(U32.to_nat((i + b : U32)), U32.to_nat(3)), Nat.sub(Nat.add(I, B), 3n), Arr.BP.U.sub((i + b : U32), 3, ge), Equal.cong(Nat, Nat, z => Nat.sub(z, 3n), U32.to_nat((i + b : U32)), Nat.add(I, B), ea))
  +hj = Nt.le.lt(Nat.sub(Nat.add(I, B), 3n), Nat.add(I, B), 1n+(4n+X), C.sub.le(3n, Nat.add(I, B)), hIB)
  +hJ = Equal.trans(Bool, Nat.is_lt(U32.to_nat((i + b - 3 : U32)), 1n+(4n+X)), Nat.is_lt(Nat.sub(Nat.add(I, B), 3n), 1n+(4n+X)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+(4n+X)), U32.to_nat((i + b - 3 : U32)), Nat.sub(Nat.add(I, B), 3n), es), hj)
  wbZ(d, (i + b - 3 : U32), (4n+X), hJ, hZ)

# I <= Z
def hIZ(+I: Nat, +ML: Nat) -> {Nat.is_lt(I, 1n+(4n+Nat.add(I, ML))) == True{} : Bool}:
  Nt.le.lt(I, Nat.add(I, ML), 1n+(4n+Nat.add(I, ML)), L.le.add(I, ML), le4(Nat.add(I, ML)))

def rdi(+d: Nat, +i: U32, +I: Nat, +ML: Nat, +hI: {U32.to_nat(i) == I : Nat}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, ML)), Arr.AR.P2(d)) == True{} : Bool}) -> {C.wb(d, i) == True{} : Bool}:
  wbZ(d, i, (4n+Nat.add(I, ML)), Equal.trans(Bool, Nat.is_lt(U32.to_nat(i), 1n+(4n+Nat.add(I, ML))), Nat.is_lt(I, 1n+(4n+Nat.add(I, ML))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+(4n+Nat.add(I, ML))), U32.to_nat(i), I, hI), hIZ(I, ML)), hZ)

# the 3-byte candidate's read: at i, or at c3 - 1 for 0 < c3 <= I
def rd2(e: Bool, +d: Nat, +i: U32, +c3: U32, +I: Nat, +ML: Nat, +hI: {U32.to_nat(i) == I : Nat}, +ec: {U32.is_eq(c3, 0) == e : Bool}, +hc3: {Nat.is_lt(U32.to_nat(c3), 1n+I) == True{} : Bool}, +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, ML)), Arr.AR.P2(d)) == True{} : Bool}) -> {C.wb(d, D.pick(e, i, (c3 - 1 : U32))) == True{} : Bool}:
  match e:
    case True{}:
      rdi(d, i, I, ML, hI, hZ)
    case False{}:
      +K = U32.to_nat(c3)
      +ne = Equal.cong(Bool, Bool, z => Bool.not(z), U32.is_eq(c3, 0), False{}, ec)
      +ec1 = G.sub1(c3, ne)
      +a1 = Nt.le.lt(K, I, 1n+(4n+Nat.add(I, ML)), hc3, hIZ(I, ML))
      +a2 = Nt.le.lt(Nat.sub(K, 1n), K, 1n+(4n+Nat.add(I, ML)), C.sub.le(1n, K), a1)
      wbZ(d, (c3 - 1 : U32), (4n+Nat.add(I, ML)), Equal.trans(Bool, Nat.is_lt(U32.to_nat((c3 - 1 : U32)), 1n+(4n+Nat.add(I, ML))), Nat.is_lt(Nat.sub(K, 1n), 1n+(4n+Nat.add(I, ML))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+(4n+Nat.add(I, ML))), U32.to_nat((c3 - 1 : U32)), Nat.sub(K, 1n), ec1), a2), hZ)

# ch_gate (searching) is the walk from mstart, its reads discharged
def ENT(+d: Nat, +t: Arr.D.BT, +h: {Arr.AR.perf(d, t) == True{} : Bool}, +hd: {Nat.is_lt(d, 32n) == True{} : Bool}, +tp: Arr.D.BT, +hp: {Arr.AR.perf(15n, tp) == True{} : Bool}, +i: U32, +n: U32, +cand: U32, +c3: U32, +chain: U32, +nice: U32, +b0: U32, +I: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +ht: {C.tle(I, tp) == True{} : Bool},
    +hc3: {Nat.is_lt(U32.to_nat(c3), 1n+I) == True{} : Bool}, +hcand: {Nat.is_lt(U32.to_nat(cand), 1n+I) == True{} : Bool},
    +hm: {Nat.is_lt(3n, U32.to_nat(G.mml(i, n))) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, U32.to_nat(G.mml(i, n)))), Arr.AR.P2(d)) == True{} : Bool},
    +hb0: {Nat.is_lt(U32.to_nat(b0), 5n+U32.to_nat(G.mml(i, n))) == True{} : Bool})
    -> {D.ch_gate(Arr.AR.toArr(t), Arr.AR.toArr(tp), i, n, cand, c3, chain, nice, b0, True{}) == C.chr(t, tp, L.V4(d, t, U32.to_nat(i)), C.mloop(U32.to_nat(chain), d, t, tp, L.V4(d, t, U32.to_nat(i)), G.mstart(d, t, L.V4(d, t, U32.to_nat(i)), L.V4(d, t, U32.to_nat(G.mj2(i, c3))), c3, cand, i, chain, nice, b0), i, G.mml(i, n), nice, chain)) : D.Ch}:
  +F = L.V4(d, t, U32.to_nat(i))
  +v = L.V4(d, t, U32.to_nat(G.mj2(i, c3)))
  +ML = U32.to_nat(G.mml(i, n))
  +S0 = G.mstart(d, t, F, v, c3, cand, i, chain, nice, b0)
  +bl = G.mbl(b0, c3, i, F, v)
  +hf = Equal.cong(Nat, U32, z => L.V4(d, t, z), U32.to_nat(i), I, hI)
  +ci = G.CI(d, t, I, F, v, c3, cand, i, n, chain, nice, b0, hI, hf, {==}, hc3, hcand, Nt.lt.succ(3n, ML, hm))
  +r3 = rdI(d, i, D.pick(U32.is_lt(bl, 3), 3, bl), I, ML, hI, pk3.lo(U32.is_lt(bl, 3), bl, {==}), pk3.hi(U32.is_lt(bl, 3), bl, ML, pk3.hi(G.mhit(b0, c3, i, F, v), b0, ML, hb0)), h2, hZ)
  G.RG(d, t, h, hd, tp, hp, i, n, cand, c3, chain, nice, b0, rdi(d, i, I, ML, hI, hZ), rd2(U32.is_eq(c3, 0), d, i, c3, I, ML, hI, {==}, hc3, hZ), r3,
    BLP(U32.to_nat(chain), d, t, tp, F, S0, i, G.mml(i, n), nice, chain, I, b0, hI, ht, hf, hm, h2, hZ, hb0, ci))

# and the walk ends with b0 or a valid match longer than b0
def ENT.inv(+d: Nat, +t: Arr.D.BT, +tp: Arr.D.BT, +i: U32, +n: U32, +cand: U32, +c3: U32, +chain: U32, +nice: U32, +b0: U32, +I: Nat,
    +hI: {U32.to_nat(i) == I : Nat}, +ht: {C.tle(I, tp) == True{} : Bool},
    +hc3: {Nat.is_lt(U32.to_nat(c3), 1n+I) == True{} : Bool}, +hcand: {Nat.is_lt(U32.to_nat(cand), 1n+I) == True{} : Bool},
    +hm: {Nat.is_lt(3n, U32.to_nat(G.mml(i, n))) == True{} : Bool}, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool},
    +hZ: {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, U32.to_nat(G.mml(i, n)))), Arr.AR.P2(d)) == True{} : Bool})
    -> {C.cinv(d, t, I, U32.to_nat(G.mml(i, n)), b0, i, C.mloop(U32.to_nat(chain), d, t, tp, L.V4(d, t, U32.to_nat(i)), G.mstart(d, t, L.V4(d, t, U32.to_nat(i)), L.V4(d, t, U32.to_nat(G.mj2(i, c3))), c3, cand, i, chain, nice, b0), i, G.mml(i, n), nice, chain)) == True{} : Bool}:
  +F = L.V4(d, t, U32.to_nat(i))
  +v = L.V4(d, t, U32.to_nat(G.mj2(i, c3)))
  +ML = U32.to_nat(G.mml(i, n))
  +S0 = G.mstart(d, t, F, v, c3, cand, i, chain, nice, b0)
  +hf = Equal.cong(Nat, U32, z => L.V4(d, t, z), U32.to_nat(i), I, hI)
  +ci = G.CI(d, t, I, F, v, c3, cand, i, n, chain, nice, b0, hI, hf, {==}, hc3, hcand, Nt.lt.succ(3n, ML, hm))
  C.SND(U32.to_nat(chain), d, t, tp, F, S0, i, G.mml(i, n), nice, chain, I, b0, hI, ht, hf, hm, h2, hXZ(d, Nat.add(I, ML), hZ), ci)

# The bounds from i + 3 < n
# -------------------------

def lt.sub(I: Nat, N: Nat, +k: Nat, h: {Nat.is_lt(Nat.add(I, k), N) == True{} : Bool}) -> {Nat.is_lt(k, Nat.sub(N, I)) == True{} : Bool}:
  match I N:
    case 0n 0n:
      h
    case 0n 1n+m:
      h
    case 1n+j 0n:
      Nt.lt0.no({Nat.is_lt(k, Nat.sub(0n, 1n+j)) == True{} : Bool}, 1n+Nat.add(j, k), h)
    case 1n+(+j) 1n+(+m):
      lt.sub(j, m, k, h)

def addsub(I: Nat, N: Nat, h: {Nat.is_lt(I, 1n+N) == True{} : Bool}) -> {Nat.add(I, Nat.sub(N, I)) == N : Nat}:
  match I N:
    case 0n 0n:
      {==}
    case 0n 1n+m:
      {==}
    case 1n+j 0n:
      Nt.lt0.no({Nat.add(1n+j, Nat.sub(0n, 1n+j)) == 0n : Nat}, j, h)
    case 1n+(+j) 1n+(+m):
      Equal.cong(Nat, Nat, z => 1n+z, Nat.add(j, Nat.sub(m, j)), m, addsub(j, m, h))

def lt.in(+I: Nat, +N: Nat, +hn: {Nat.is_lt(Nat.add(I, 3n), N) == True{} : Bool}) -> {Nat.is_lt(I, 1n+N) == True{} : Bool}:
  Nt.lt.succ(I, N, Nt.le.lt(I, Nat.add(I, 3n), N, L.le.add(I, 3n), hn))

# n - i without wrap
def ni.ok(+i: U32, +n: U32, +I: Nat, +N: Nat, +hI: {U32.to_nat(i) == I : Nat}, +hN: {U32.to_nat(n) == N : Nat}, +hn: {Nat.is_lt(Nat.add(I, 3n), N) == True{} : Bool}) -> {U32.to_nat((n - i : U32)) == Nat.sub(N, I) : Nat}:
  +f = Arr.BP.lt.succ.flip(I, N, lt.in(I, N, hn))
  +ge = Equal.trans(Bool, Nat.is_lt(U32.to_nat(n), U32.to_nat(i)), Nat.is_lt(N, U32.to_nat(i)), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, U32.to_nat(i)), U32.to_nat(n), N, hN),
    Equal.trans(Bool, Nat.is_lt(N, U32.to_nat(i)), Nat.is_lt(N, I), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(N, z), U32.to_nat(i), I, hI), f))
  Equal.trans(Nat, U32.to_nat((n - i : U32)), Nat.sub(U32.to_nat(n), U32.to_nat(i)), Nat.sub(N, I), Arr.BP.U.sub(n, i, ge),
    Equal.trans(Nat, Nat.sub(U32.to_nat(n), U32.to_nat(i)), Nat.sub(N, U32.to_nat(i)), Nat.sub(N, I), Equal.cong(Nat, Nat, z => Nat.sub(z, U32.to_nat(i)), U32.to_nat(n), N, hN), Equal.cong(Nat, Nat, z => Nat.sub(N, z), U32.to_nat(i), I, hI)))

def mlb(c: Bool, +i: U32, +n: U32, +I: Nat, +N: Nat, +hI: {U32.to_nat(i) == I : Nat}, +hN: {U32.to_nat(n) == N : Nat}, +ec: {U32.is_lt((n - i : U32), 258) == c : Bool}, +hn: {Nat.is_lt(Nat.add(I, 3n), N) == True{} : Bool}) -> {Bool.and(Nat.is_lt(3n, U32.to_nat(D.pick(c, (n - i : U32), 258))), Nat.is_lt(Nat.add(I, U32.to_nat(D.pick(c, (n - i : U32), 258))), 1n+N)) == True{} : Bool}:
  match c:
    case True{}:
      +es = ni.ok(i, n, I, N, hI, hN, hn)
      +a1 = Equal.trans(Bool, Nat.is_lt(3n, U32.to_nat((n - i : U32))), Nat.is_lt(3n, Nat.sub(N, I)), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(3n, z), U32.to_nat((n - i : U32)), Nat.sub(N, I), es), lt.sub(I, N, 3n, hn))
      +eA = Equal.trans(Nat, Nat.add(I, U32.to_nat((n - i : U32))), Nat.add(I, Nat.sub(N, I)), N, Equal.cong(Nat, Nat, z => Nat.add(I, z), U32.to_nat((n - i : U32)), Nat.sub(N, I), es), addsub(I, N, lt.in(I, N, hn)))
      +a2 = Equal.trans(Bool, Nat.is_lt(Nat.add(I, U32.to_nat((n - i : U32))), 1n+N), Nat.is_lt(N, 1n+N), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, 1n+N), Nat.add(I, U32.to_nat((n - i : U32))), N, eA), Nt.lt.self2(N))
      Arr.BP.and.mk(Nat.is_lt(3n, U32.to_nat((n - i : U32))), Nat.is_lt(Nat.add(I, U32.to_nat((n - i : U32))), 1n+N), a1, a2)
    case False{}:
      +es = ni.ok(i, n, I, N, hI, hN, hn)
      +K = U32.to_nat(258)
      +nl = Equal.trans(Bool, Nat.is_lt(Nat.sub(N, I), K), Nat.is_lt(U32.to_nat((n - i : U32)), K), False{}, Equal.cong(Nat, Bool, z => Nat.is_lt(z, K), Nat.sub(N, I), U32.to_nat((n - i : U32)), Equal.sym(Nat, U32.to_nat((n - i : U32)), Nat.sub(N, I), es)),
        Equal.trans(Bool, Nat.is_lt(U32.to_nat((n - i : U32)), K), U32.is_lt((n - i : U32), 258), False{}, L.u.lt((n - i : U32), 258), ec))
      +a0 = addl.le(I, K, Nat.sub(N, I), nlt.le(Nat.sub(N, I), K, nl))
      +a2 = Equal.trans(Bool, Nat.is_lt(Nat.add(I, K), 1n+N), Nat.is_lt(Nat.add(I, K), 1n+Nat.add(I, Nat.sub(N, I))), True{}, Equal.cong(Nat, Bool, z => Nat.is_lt(Nat.add(I, K), 1n+z), N, Nat.add(I, Nat.sub(N, I)), Equal.sym(Nat, Nat.add(I, Nat.sub(N, I)), N, addsub(I, N, lt.in(I, N, hn)))), a0)
      Arr.BP.and.mk(Nat.is_lt(3n, K), Nat.is_lt(Nat.add(I, K), 1n+N), {==}, a2)

# maxlen = min(n - i, 258) is more than 3 and ends at most at n
def MLB(+i: U32, +n: U32, +I: Nat, +N: Nat, +hI: {U32.to_nat(i) == I : Nat}, +hN: {U32.to_nat(n) == N : Nat}, +hn: {Nat.is_lt(Nat.add(I, 3n), N) == True{} : Bool}) -> {Bool.and(Nat.is_lt(3n, U32.to_nat(G.mml(i, n))), Nat.is_lt(Nat.add(I, U32.to_nat(G.mml(i, n))), 1n+N)) == True{} : Bool}:
  mlb(U32.is_lt((n - i : U32), 258), i, n, I, N, hI, hN, {==}, hn)

# reads below n + 4 stay in the array once 1 + q4(4 + N) < 2^d
def ZB(+d: Nat, +I: Nat, +ML: Nat, +N: Nat, +hle: {Nat.is_lt(Nat.add(I, ML), 1n+N) == True{} : Bool}, +hN: {Nat.is_lt(1n+Pk.q4(4n+N), Arr.AR.P2(d)) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.q4(4n+Nat.add(I, ML)), Arr.AR.P2(d)) == True{} : Bool}:
  Nt.le.lt(1n+Pk.q4(4n+Nat.add(I, ML)), 1n+Pk.q4(4n+N), Arr.AR.P2(d), L.q4.mono(4n+Nat.add(I, ML), 4n+N, hle), hN)

# 4 + Y < 4 P gives 1 + q4(Y) < P (so N + 9 <= 4 P2(d) gives ZB's hN)
def qinv(+Y: Nat, +P: Nat, +h: {Nat.is_lt(4n+Y, Nat.double(Nat.double(P))) == True{} : Bool}) -> {Nat.is_lt(1n+Pk.q4(Y), P) == True{} : Bool}:
  Pk.q4.lt(4n+Y, P, h)
