# Batch Y, part (b), the pad: sbany's stored loop from any start leaves a
# byte-aligned writer (bit count 0), as l0loop's LOOP.cnt / OUT.cnt for
# start 0 (PROOF-PLAN.md, "Batch Y").
import Base
import ./spec.bend as S
import ./stream.bend as St
import ../../proof-kit/array.bend as Arr
import ../../proof-kit/packed.bend as Pk
import ../../proof-kit/lists.bend as Lk
import ./sink.bend as Sk
import ./writer.bend as Wr
import ./level0.bend as L0
import ./l0loop.bend as L0l
import ../../proof-kit/divmod.bend as DM
import ./sbany.bend as SB
import ../deflate.bend as D

# one block from any writer ends with no bits waiting
def STEPG.cnt(+d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +r: Nat, +len: U32, +L: Nat, +hL: {U32.to_nat(len) == L : Nat}, +hL16: {Nat.is_lt(L, Arr.C4.Nat.up(16n, 1n)) == True{} : Bool}, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(L, r)), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +fin: Bool, +rs: List<&2, U32>, +J: Nat) -> {U32.to_nat(Wr.aw.cnt(SB.abg(d0, a, len, fin, rs, J))) == 0n : Nat}:
  +hz = L0l.lenz(len, L, hL, hL16)
  +H = L0.ahead(d0, a, len, fin)
  Equal.trans(Nat, U32.to_nat(Wr.aw.cnt(SB.abg(d0, a, len, fin, rs, J))), U32.to_nat(Wr.aw.cnt(H)), 0n,
    Equal.cong(U32, Nat, x => U32.to_nat(x), Wr.aw.cnt(SB.abg(d0, a, len, fin, rs, J)), Wr.aw.cnt(H), L0.FAST.cnt(len, d0, Wr.aw.h(H), Wr.aw.C(H), Wr.aw.p(H), Wr.aw.buf(H), Wr.aw.cnt(H), rs, J)),
    L0.HEAD.cnt(d0, a, dm, hw, hdm30, Nat.add(L, r), hs, len, hz, fin))

# the loop
def LOOPG.cnt(p: Nat, +W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +k: U32, +K: Nat, +hK: {U32.to_nat(k) == K : Nat}, +J: Nat, +hJ: {Nat.mul(K, W) == J : Nat}, +r: Nat, +hr: {Nat.is_lt(r, W) == True{} : Bool}, +cov: U32, +hN: {Nat.add(J, Nat.add(Nat.mul(p, W), r)) == U32.to_nat(cov) : Nat}, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +I: Nat, +hI: {Nat.add(SN, J) == I : Nat}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(p, W), r), Nat.add(Nat.mul(p, 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +count: U32, +final: Bool, +rs: List<&2, U32>) -> {U32.to_nat(Wr.aw.cnt(SB.aloopS(1n+p, d0, a, k, S, cov, count, final, rs))) == 0n : Nat}:
  match p:
    case 0n:
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, r), W, r), r, L0l.F.L(W, eW, k, K, hK, J, hJ, r, cov, hN, d, h2, hNd), L0l.pkR(Nat.is_lt(W, r), W, r, {==}, hr))
      +hL16 = L0l.lt.rw(U32.to_nat(L0l.blen(k, cov)), r, eL, Arr.C4.Nat.up(16n, 1n), Arr.BP.lt.trans(r, W, Arr.C4.Nat.up(16n, 1n), hr, L0l.wup(W, eW)))
      +hsS = L0l.lt.rw(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(L0l.blen(k, cov)), T)), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(r, T)), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, T)), Sk.hn(Wr.aw.h(a))), U32.to_nat(L0l.blen(k, cov)), r, eL), Lk.Bd(dm), hs)
      STEPG.cnt(d0, a, dm, hw, hdm30, T, L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(SB.bjS(S, k)))
    case 1n+(+q):
      +Z = Nat.add(Nat.mul(q, W), r)
      +X = Nat.add(Nat.mul(1n+q, 20n), T)
      +eN = L0l.M.eN(W, q, r, J, U32.to_nat(cov), hN)
      +eL = Equal.trans(Nat, U32.to_nat(L0l.blen(k, cov)), Bool.pick(Nat, Nat.is_lt(W, Nat.add(W, Z)), W, Nat.add(W, Z)), W, L0l.F.L(W, eW, k, K, hK, J, hJ, Nat.add(W, Z), cov, eN, d, h2, hNd), L0l.pkW(Nat.is_lt(W, Nat.add(W, Z)), W, Z, {==}))
      +hL16 = L0l.lt.rw(U32.to_nat(L0l.blen(k, cov)), W, eL, Arr.C4.Nat.up(16n, 1n), L0l.wup(W, eW))
      +hsS = L0l.M.hs(W, q, r, X, U32.to_nat(L0l.blen(k, cov)), eL, Sk.hn(Wr.aw.h(a)), Lk.Bd(dm), hs)
      +a1 = SB.abg(d0, a, L0l.blen(k, cov), L0l.bfin(k, count, final), rs, U32.to_nat(SB.bjS(S, k)))
      +hw1 = SB.STEPG.wi(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(SB.bjS(S, k)))
      +hs1 = L0l.M.sl(Z, Nat.add(Nat.mul(q, 20n), T), Sk.hn(Wr.aw.h(a1)), Lk.Bd(dm), SB.STEPG.sl(d0, a, dm, hw, hdm30, Nat.add(Z, X), L0l.blen(k, cov), U32.to_nat(L0l.blen(k, cov)), {==}, hL16, hsS, L0l.bfin(k, count, final), rs, U32.to_nat(SB.bjS(S, k))))
      +hK1 = L0l.M.K(W, hW0, k, K, hK, J, hJ, Nat.add(W, Z), U32.to_nat(cov), eN, d, h2, hNd)
      +hJ1 = Equal.cong(Nat, Nat, z => Nat.add(W, z), Nat.mul(K, W), J, hJ)
      +hI1 = SB.IW(SN, W, J, I, hI)
      +hN1 = L0l.M.N1(W, Z, J, U32.to_nat(cov), eN)
      LOOPG.cnt(q, W, eW, hW0, (k + 1 : U32), 1n+K, hK1, Nat.add(W, J), hJ1, r, hr, cov, hN1, d, h2, hNd, S, SN, hS, hSN, Nat.add(W, I), hI1, d0, a1, dm, hw1, hdm30, T, hs1, count, final, rs)

# Exported: stored_out from start S leaves no bits waiting
def OUTG.cnt(+W: Nat, +eW: {U32.to_nat(65535) == W : Nat}, +hW0: {Nat.is_lt(0n, W) == True{} : Bool}, +cov: U32, +d: Nat, +h2: {Nat.is_lt(2n+d, 32n) == True{} : Bool}, +hNd: {Nat.is_lt(U32.to_nat(cov), Lk.Bd(d)) == True{} : Bool}, +S: U32, +SN: Nat, +hS: {U32.to_nat(S) == SN : Nat}, +hSN: {Nat.is_lt(Nat.add(SN, U32.to_nat(cov)), Lk.Bd(d)) == True{} : Bool}, +d0: Nat, +a: Wr.AW, +dm: Nat, +hw: {Wr.wi(d0, a, dm) == True{} : Bool}, +hdm30: {Nat.is_lt(2n+dm, 32n) == True{} : Bool}, +T: Nat, +hs: {Nat.is_lt(Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Lk.Bd(dm)) == True{} : Bool}, +final: Bool, +rs: List<&2, U32>) -> {U32.to_nat(Wr.aw.cnt(SB.aloopS(1n+U32.to_nat((cov / 65535 : U32)), d0, a, 0, S, cov, (cov / 65535 + 1 : U32), final, rs))) == 0n : Nat}:
  +eD = L0l.OUT.d(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hr = L0l.OUT.r(cov, DM.div.ok(cov, 65535, L0l.c.pos65(), L0l.c.big65()), W, eW)
  +hs0 = L0l.lt.rw(Nat.add(Nat.add(36n, Nat.add(Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.add(36n, Nat.add(U32.to_nat(cov), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Equal.cong(Nat, Nat, z => Nat.add(Nat.add(36n, Nat.add(z, Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), 20n), T))), Sk.hn(Wr.aw.h(a))), Nat.add(Nat.mul(U32.to_nat((cov / 65535 : U32)), W), U32.to_nat((cov % 65535 : U32))), U32.to_nat(cov), eD), Lk.Bd(dm), hs)
  LOOPG.cnt(U32.to_nat((cov / 65535 : U32)), W, eW, hW0, 0, 0n, {==}, 0n, {==}, U32.to_nat((cov % 65535 : U32)), hr, cov, eD, d, h2, hNd, S, SN, hS, hSN, SN, SB.a0r(SN), d0, a, dm, hw, hdm30, T, hs0, (cov / 65535 + 1 : U32), final, rs)
